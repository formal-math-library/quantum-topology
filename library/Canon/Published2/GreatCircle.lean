/-
The twists of the complement of the unknotted great circle of the 3-sphere.
-/
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Links2.GreatCircle.FullTwist

/-!
# The unknotted great circle

The 3-sphere is the unit sphere of `ℝ⁴`, read as `ℂ²` with `z = x₀ + i x₁` and `w = x₂ + i x₃`.  The
great circle `w = 0` is an unknot.  It bounds the discs on which `w` has a fixed argument, and these
discs fill its complement.

## Main definition

* `Published2.GreatCircle.rolfsenTwist k`: the twist of the complement of the great circle.
-/

open Metric

namespace Published2.GreatCircle

/-- A full twist keeps the unit sphere. -/
private theorem fullTwist_mem (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Kirby.fullTwist k x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, Kirby.norm_fullTwist, mem_sphere_zero_iff_norm.1 x.2]

/-- A full twist is continuous on the complement of the great circle. -/
private theorem continuous_fullTwist (k : ℤ) :
    Continuous fun x : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0} =>
      Kirby.fullTwist k x.1 :=
  (continuousOn_fullTwist k).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2

/-- The **`k`-fold Rolfsen twist** about the unknotted great circle `w = 0` of the 3-sphere: the
homeomorphism `(z, w) ↦ (z (w / |w|) ^ k, w)` of the complement of the circle.  The complement is
cut open along a disc that the circle bounds, one side of the cut is turned `k` full times, and the
two sides are glued together again.  The twist keeps `|w|`, so that it restricts to a homeomorphism
of the exterior `|w| ≥ ε` of every round tubular neighbourhood of the circle.

See more: kegel-legendrian-knot-complement p.4
Convention: given on the complement of the circle, which contains the exteriors of the source; the turning is spread evenly over the discs that the circle bounds; for `k > 0` they are turned counterclockwise in `z` as `w` runs counterclockwise. -/
noncomputable def rolfsenTwist (k : ℤ) :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0} ≃ₜ
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0} where
  toFun x := ⟨⟨Kirby.fullTwist k x.1, fullTwist_mem _ x.1⟩, x.2⟩
  invFun x := ⟨⟨Kirby.fullTwist (-k) x.1, fullTwist_mem _ x.1⟩, x.2⟩
  left_inv x := by simp [Kirby.fullTwist_fullTwist, Kirby.fullTwist_zero]
  right_inv x := by simp [Kirby.fullTwist_fullTwist, Kirby.fullTwist_zero]
  continuous_toFun := ((continuous_fullTwist _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_fullTwist _).subtype_mk _).subtype_mk _

end Published2.GreatCircle
