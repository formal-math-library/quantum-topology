/-
Tangles of a marked surface with their ends moved off the marked points, after Lê, Triangular
decomposition of skein algebras, §6.1.
-/
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Published5.PlusSubalgebra
import Canon.Skein.MullerAlgebra

/-!
# Moving the ends of a tangle off the marked points

The ends of a tangle in Muller's skein algebra lie over the marked points of a surface, those of a
stated tangle over the boundary edges of the punctured surface, in which the marked points are
missing.  Moving the ends slightly along the boundary, at their heights, and giving all of them the
state `+` turns a tangle of the first kind into one of the second kind.  This induces a linear map
from Muller's skein algebra to the subalgebra of the stated skein algebra that the tangles with all
states `+` span.

## Main definitions

* `Published5.IsPuncturedSurface P U`: the open set `U` is the surface without its marked points
  and without the boundary components that carry none.
* `Published5.IsEndPush o P Φ`: the isotopy `Φ` of the surface moves the marked points `P` slightly
  along the boundary, in the direction that `o` induces on it.
* `Published5.IsEndShift o T T'`: the stated tangle `T'` is the tangle `T` with its ends moved off
  the marked points.
* `Published5.IsShiftHom o f`: the linear map `f` sends the class of every tangle to the class of
  the tangle with moved ends.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open Skein

section Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The open subset `U` of the surface `S` is the **punctured surface** of the marked surface
`(S, P)`, whose marked points are finitely many points of the boundary: `U` is `S` without them and
without the components of the boundary that contain none of them.

See more: le-triangular p.28 -/
structure IsPuncturedSurface (P : Set S) (U : TopologicalSpace.Opens S) : Prop where
  /-- There are finitely many marked points. -/
  finite : P.Finite
  /-- They lie on the boundary. -/
  subset_boundary : P ⊆ (𝓡∂ 2).boundary S
  /-- The missing points are the marked points and the points of the boundary components without
  marked points. -/
  compl_eq : (U : Set S)ᶜ = P ∪ {x ∈ (𝓡∂ 2).boundary S |
    Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P}

end Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The isotopy `Φ` of the surface `S` moves the points of `P` **slightly along the boundary**, in
the direction that the orientation `o` induces on it.  The isotopy is given as a diffeomorphism of
`ℝ × S` which preserves the first coordinate, the time, and is the identity at the time `0`.  There
are pairwise disjoint half-discs in `S`, one around each point of `P`, outside which nothing moves,
and at every time in `(0, 1]` each point `b` of `P` is at a boundary point of its half-disc that
comes after `b`. -/
def IsEndPush (o : Manifold.Orientation (𝓡∂ 2) S) (P : Set S)
    (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)) : Prop :=
  (∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
  ∃ ψ : P → EuclideanHalfSpace 2 → S,
    (∀ b, IsOrientedHalfDisc o (ψ b) ∧ ψ b 0 = b) ∧
    (Pairwise fun b c => Disjoint (ψ b '' standardHalfDisc) (ψ c '' standardHalfDisc)) ∧
    (∀ t x, (∀ b, x ∉ ψ b '' standardHalfDisc) → Φ (t, x) = (t, x)) ∧
    ∀ b : P, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ y ∈ standardHalfDisc,
      y.1 0 = 0 ∧ y.1 1 < 0 ∧ Φ (t, b) = (t, ψ b y)

variable {P : Set S} {U : TopologicalSpace.Opens S}

/-- The stated tangle `T'` of the punctured surface `U` is the tangle `T` of the marked surface
`(S, P)` **with its ends moved off the marked points**: an isotopy of `S` moves the marked points
slightly along the boundary, in the direction that the orientation `o` of `S` induces on it, and at
its end carries `T` to `T'`, every point keeping its height, and all ends of `T'` have the state
`+`.

See more: le-triangular p.28
Convention: the direction of the boundary is an argument, given by an orientation o, which is that of S in the source and may be the opposite one; heights are real numbers. -/
def IsEndShift (o : Manifold.Orientation (𝓡∂ 2) S) (T : MarkedTangle (𝓡∂ 2) P)
    (T' : StatedSurfaceTangle (𝓡∂ 2) U) : Prop :=
  IsPuncturedSurface P U ∧ Export.IsPlusStated T' ∧ ∃ Φ, IsEndPush o P Φ ∧
    (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
      (fun p : S × ℝ => ((Φ (1, p.1)).2, p.2)) '' T.1.1

/-- The linear map `f` from Muller's skein algebra of the marked surface `(S, P)` to the algebra of
the stated tangles of the punctured surface `U` whose states are all `+` **moves the ends off the
marked points**: it sends the class of every tangle to the class of the tangle with moved ends.

See more: le-triangular p.28
Convention: r is the square root of the parameter. -/
def IsShiftHom (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] {r : Rˣ}
    (f : MullerSkein o P R (r ^ 2) →ₗ[R] plusSubalgebra (o.restrictOpens U) R r) : Prop :=
  IsPuncturedSurface P U ∧ ∀ T T', IsEndShift o T T' →
    (f (MullerSkein.mk o P R (r ^ 2) T) : StatedSkein (o.restrictOpens U) R r) =
      StatedSkein.mk _ R r T'

end Published5
