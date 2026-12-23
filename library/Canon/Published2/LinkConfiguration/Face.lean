/-
The faces of the compactified configuration space of a Jacobi diagram on a link.
-/
import Canon.Published2.LinkIntegral.Integral

/-!
# The faces of the compactified configuration space of a diagram on a link

The configurations of a Jacobi diagram on a link have a compactification of Fulton–MacPherson type,
a manifold with corners.  Its faces at finite distance, which are strata of codimension one, are
given by the sets of vertices that run together at comparable speeds.  A point of the face of `A`
consists of a configuration in which the vertices in `A` have one point, and of a microscopic
configuration of these vertices in the tangent space, modulo translations and positive dilations.
The legs in `A` lie on the tangent of the link, so they are consecutive legs of one component.

## Main definitions

* `Published2.LinkConfiguration.IsFaceLabel D A`: the vertices in `A` can run together.
* `Published2.LinkConfiguration.IsFacePoint D γ A x u`: a point of the open face of `A`.
-/

open Jacobi Published2.LinkIntegral

namespace Published2.LinkConfiguration

variable {S : Type}

/-- The set `A` of vertices of a Jacobi diagram `D` on a link is the **label of a face** of the
compactified configuration space, at which the vertices in `A` run together: `A` has at least two
elements, and its legs are the legs `u` of an arc of one component `s` of the link, all other legs
of `s` being on the complementary arc.

See more: thurston-integral-expressions-vassiliev p.12
See more: poirier-configuration-space-integral p.11
Convention: as for Thurston every set of vertices is blown up, also one that the edges of `D` do not connect; Poirier blows up connected sets only and so has fewer faces; the faces at which vertices go to infinity are left out. -/
def IsFaceLabel (D : TangleDiagram S) (A : Finset (D.V ⊕ D.L)) : Prop :=
  2 ≤ A.card ∧ ∃ (s : S) (u v : List D.L),
    (u ++ v).IsRotated (D.legs s) ∧ ∀ l, Sum.inr l ∈ A ↔ l ∈ u

/-- The configuration `x` and the microscopic configuration `u` are a point of the open **face of
`A`** in the compactified configuration space of a Jacobi diagram `D` on a link `γ`, a family of
closed curves of period `2π` in `ℝ³`.  In `x` exactly the vertices in `A` have one point.  The
microscopic configuration gives them different points of the tangent space, modulo translations and
positive dilations; those of the legs in `A` lie on a line in the direction of the tangent of the
link, in the order of the link.

See more: thurston-integral-expressions-vassiliev p.12
See more: poirier-configuration-space-integral p.11
Convention: a point of a circle is its parameter in `[0, 2π)`; a microscopic configuration is given by its representative with sum zero and norm one, and by zero outside `A`; as for Thurston `A` need not be connected by edges of `D`, as it is for Poirier; no faces at infinity. -/
structure IsFacePoint (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    (A : Finset (D.V ⊕ D.L)) (x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3)))
    (u : D.V ⊕ D.L → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The parameters of the legs are in `[0, 2π)`. -/
  mem_Ico : ∀ l, x.1 l ∈ Set.Ico 0 (2 * Real.pi)
  /-- Two different vertices have one point exactly when both are in `A`. -/
  eq_iff : ∀ a b, vertexPoint D γ x a = vertexPoint D γ x b ↔ a = b ∨ a ∈ A ∧ b ∈ A
  /-- The microscopic configuration is zero outside `A`. -/
  eq_zero : ∀ a ∉ A, u a = 0
  /-- The microscopic configuration has sum zero. -/
  sum_eq_zero : ∑ a ∈ A, u a = 0
  /-- The microscopic configuration has norm one. -/
  norm_eq_one : ∑ a ∈ A, ‖u a‖ ^ 2 = 1
  /-- The microscopic configuration separates the vertices in `A`. -/
  injOn : Set.InjOn u A
  /-- The legs of a component are in their cyclic order, those in `A` along the tangent. -/
  order : ∀ s, ∃ r : List D.L, r.IsRotated (D.legs s) ∧ r.Pairwise fun a b => x.1 a ≤ x.1 b ∧
    (Sum.inr a ∈ A → Sum.inr b ∈ A →
      ∃ c : ℝ, 0 < c ∧ u (Sum.inr b) - u (Sum.inr a) = c • deriv (γ s) (x.1 a))

end Published2.LinkConfiguration
