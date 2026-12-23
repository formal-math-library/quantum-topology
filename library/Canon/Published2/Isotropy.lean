/-
The isotropy representation of hyperbolic 3-space.
-/
import Canon.Lemmas.Links2.Isotropy

/-!
# The isotropy representation of hyperbolic 3-space

## Main definitions

* `Published2.Isotropy.isotropy`: the representation of `SU(2)` by rotations of the tangent space of
  hyperbolic 3-space at the point `(0, 1)`.
-/

noncomputable section

namespace Published2.Isotropy

open Hyperbolic UpperHalfSpace

/-- The isotropy representation of hyperbolic 3-space: the matrices of `SU(2)`, which are the
matrices of `SL(2, ℂ)` whose isometry fixes the point `(0, 1)` of the upper half-space, act on the
tangent space there by the differentials of their isometries.  These are the rotations.

See more: standard textbooks
Convention: the tangent space is `ℂ × ℝ`, in the coordinates `(z, t)`; the base point is the point `j` of the model by quaternions `z + t j`; the matrices `U` and `-U` give the same rotation. -/
def isotropy : Matrix.specialUnitaryGroup (Fin 2) ℂ →* (ℂ × ℝ →L[ℝ] ℂ × ℝ) where
  toFun U := fderiv ℝ (coordinateMap (moebius (toSL U))) (0, 1)
  map_one' := by
    rw [map_one, map_one]
    exact fderiv_coordinateMap_one basePoint
  map_mul' U V := by
    have h := fderiv_coordinateMap_mul (moebius (toSL U)) (moebius (toSL V)) basePoint
    rw [moebius_toSL, ← map_mul, ← map_mul] at h
    exact h

end Published2.Isotropy

end
