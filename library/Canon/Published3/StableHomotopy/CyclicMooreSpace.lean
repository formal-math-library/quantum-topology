/-
The Moore spaces of the finite cyclic groups, as quotients of the closed disc.
-/
import Canon.Topology.Homotopy.WellPointed
import Mathlib.Analysis.Complex.Basic

/-!
# Moore spaces of cyclic groups

Attaching a disc to a circle along the map `u ↦ u ^ m` gives, for `m ≥ 1`, a Moore space
`M(ℤ / m, 1)`: a CW complex with one cell in each of the dimensions `0`, `1` and `2` whose reduced
homology is `ℤ / m` in degree `1` and zero in the other degrees.  As the circle is the image of
the boundary of the disc, the space is a quotient of the disc alone, by the relation that
identifies the points of the boundary with the same `m`-th power.

## Main definitions

* `Published3.mooreSetoid m`: the relation on the closed unit disc.
* `Published3.cyclicMooreSpace m`: the quotient, based at the class of `1`.
-/

open Metric

namespace Published3

/-- The equivalence relation on the closed unit disc of the complex plane that attaches the disc to
a circle by the map of degree `m`: two different points are equivalent when both lie on the unit
circle and have the same `m`-th power.  For `m ≥ 1` the classes of the points of the unit circle
form again a circle, with the `m`-th power as coordinate, and the boundary of the disc runs `m`
times around it.

See more: schwede-symmetric-spectra p.321 ; Miller, Lectures on Algebraic Topology, Lecture 18, before
Theorem 18.5
Convention: the disc is glued to the circle of the `m`-th powers of its own boundary points, so no separate circle is needed; for m = 0 all boundary points are equivalent. -/
def mooreSetoid (m : ℕ) : Setoid (closedBall (0 : ℂ) 1) where
  r u v := u = v ∨ ‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1 ∧ (u : ℂ) ^ m = (v : ℂ) ^ m
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.imp Eq.symm fun ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩
      trans := by
        rintro u v w (rfl | ⟨hu, hv, h⟩) (rfl | ⟨hv', hw, h'⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hv', hw, h'⟩
        · exact Or.inr ⟨hu, hv, h⟩
        · exact Or.inr ⟨hu, hw, h.trans h'⟩ }

/-- The *Moore space of the cyclic group `ℤ / m`*, for `m ≥ 1`: the space `S¹ ∪_m D²` obtained by
attaching a disc to the circle along the map `u ↦ u ^ m`, with the point `1` of the circle as base
point.  Its reduced homology is `ℤ / m` in degree `1` and zero in the other degrees.

See more: schwede-symmetric-spectra p.321 ; schwede-symmetric-spectra p.284
Convention: the natural number m is arbitrary; for m = 0 the whole boundary of the disc becomes one point and the space is the 2-sphere, the Moore space of ℤ in degree 2. -/
noncomputable def cyclicMooreSpace (m : ℕ) : PointedTopCat.{0} :=
  PointedTopCat.of (Quotient (mooreSetoid m)) (Quotient.mk _ ⟨1, by simp⟩)

end Published3
