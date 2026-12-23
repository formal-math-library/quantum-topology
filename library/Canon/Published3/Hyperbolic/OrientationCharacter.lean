import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Mathlib.Algebra.Ring.Int.Units

/-!
# The orientation character of hyperbolic 3-space

An isometry of hyperbolic 3-space preserves the orientation or reverses it, and the isometries of
the first kind are the kernel of a homomorphism to `{1, -1}`.

## Main definitions

* `Published3.Hyperbolic.orientationCharacter`: the homomorphism.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic UpperHalfSpace

/-- The sign of the determinant of the differential of an isometry does not depend on the point. -/
theorem det_fderiv_pos_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    0 < (fderiv ℝ (coordinateMap g) (coords p)).det ↔
      0 < (fderiv ℝ (coordinateMap g) (0, 1)).det :=
  (mem_range_moebius_iff_det_fderiv_pos g p).symm.trans
    (mem_range_moebius_iff_det_fderiv_pos g (UpperHalfSpace.mk 0 1 one_pos))

open Classical in
/-- The **orientation character** of the isometry group of hyperbolic 3-space: the homomorphism to
`{1, -1}` that has the value `1` at the isometries that preserve the orientation and `-1` at those
that reverse it. The value at `g` is the sign of the determinant of the differential of `g` in the
coordinates `(z, t)` of the upper half-space, taken at the point `(0, 1)`; it is the same at every
point.

See more: standard textbooks -/
noncomputable def orientationCharacter : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* ℤˣ where
  toFun g := if 0 < (fderiv ℝ (coordinateMap g) (0, 1)).det then 1 else -1
  map_one' := by
    rw [if_pos]
    rw [← det_fderiv_pos_iff 1 (UpperHalfSpace.mk 0 1 one_pos), fderiv_coordinateMap_one]
    simp [ContinuousLinearMap.det]
  map_mul' g h := by
    let p := UpperHalfSpace.mk 0 1 one_pos
    have e : (fderiv ℝ (coordinateMap (g * h : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords p)).det =
        (fderiv ℝ (coordinateMap g) (coords (h p))).det *
          (fderiv ℝ (coordinateMap h) (coords p)).det := by
      rw [fderiv_coordinateMap_mul]
      exact LinearMap.det_comp _ _
    simp only [← det_fderiv_pos_iff _ p, e]
    simp only [det_fderiv_pos_iff g p, ← det_fderiv_pos_iff g (h p)]
    rcases (det_fderiv_coordinateMap_ne_zero g (h p)).lt_or_gt with hg | hg <;>
      rcases (det_fderiv_coordinateMap_ne_zero h p).lt_or_gt with hh | hh
    · rw [if_pos (mul_pos_of_neg_of_neg hg hh), if_neg hg.not_gt, if_neg hh.not_gt]
      rfl
    · rw [if_neg (mul_neg_of_neg_of_pos hg hh).not_gt, if_neg hg.not_gt, if_pos hh]
      rfl
    · rw [if_neg (mul_neg_of_pos_of_neg hg hh).not_gt, if_pos hg, if_neg hh.not_gt]
      rfl
    · rw [if_pos (mul_pos hg hh), if_pos hg, if_pos hh]
      rfl

end Published3.Hyperbolic
