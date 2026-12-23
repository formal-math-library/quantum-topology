/-
The Kuhn triangulation of a set of unit cubes and its pivoting rule.
-/
import Canon.Published3.Topology.KuhnTriangulation
import Mathlib.Algebra.Order.Pi
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The Kuhn triangulation of a set of unit cubes

The Kuhn (Freudenthal) triangulation of `ℝ^N` cuts every unit cube with integral vertices into `N!`
simplices, one for each order in which the coordinates can be raised on the way from the lowest
corner `c` of the cube to the highest.  So its simplices of dimension `N` are given by the pairs of
a lattice point `c` and a permutation `σ` of the coordinates.

## Main definitions

* `Published2.Kuhn.complex C`: the simplicial complex formed by the triangulations of a set of
  cubes.
* `Published2.Kuhn.pivot c σ k`: the simplex on the other side of a face of a simplex.
-/

namespace Published2.Kuhn

/-- The simplicial complex formed by the **Kuhn triangulations of a set of unit cubes**, which are
given by the set `C` of their lowest corners.  Its faces are the simplices of the Kuhn triangulation
of `ℝ^N` whose points are vertices of one of the cubes.  The set of all lattice points gives the
Kuhn triangulation of `ℝ^N`.

See more: standard textbooks -/
def complex {N : ℕ} (C : Set (Fin N → ℤ)) : PreAbstractSimplicialComplex (Fin N → ℤ) where
  faces := {s | s ∈ (Published3.kuhnTriangulation (Fin N)).faces ∧
    ∃ c ∈ C, ∀ v ∈ s, v ∈ Set.Icc c (c + 1)}
  isRelLowerSet_faces := fun _ ⟨hs, c, hc, hsc⟩ => ⟨hs.1, fun _ ht hne =>
    ⟨((Published3.kuhnTriangulation _).isRelLowerSet_faces hs).2 ht hne, c, hc,
      fun v hv => hsc v (ht hv)⟩⟩

/-- The **pivoting rule** of the Kuhn triangulation.  The simplex given by the lattice point `c` and
the permutation `σ` has the vertices `v₀ = c` and `vₖ₊₁ = vₖ + e`, where `e` is the unit vector of
the coordinate `σ k`.  The simplex on the other side of the face opposite to `vₖ` contains the same
vertices except `vₖ`; the value `pivot c σ k` is its lattice point and its permutation.

If the first vertex is replaced, the coordinate `σ 0` is raised last instead of first, and the
lowest vertex is `v₁`.  If the last vertex is replaced, the coordinate that was raised last is
raised first, on the way from a new lowest vertex to `v₀`.  Otherwise the coordinates `σ (k - 1)`
and `σ k` are exchanged, and the new simplex lies in the same cube.

See more: standard textbooks -/
def pivot {n : ℕ} (c : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) :
    Fin (n + 2) → (Fin (n + 1) → ℤ) × Equiv.Perm (Fin (n + 1)) :=
  Fin.cases (c + Pi.single (σ 0) 1, σ * finRotate (n + 1)) <|
    Fin.lastCases (c - Pi.single (σ (Fin.last n)) 1, σ * (finRotate (n + 1))⁻¹) fun k =>
      (c, σ * Equiv.swap k.castSucc k.succ)

end Published2.Kuhn
