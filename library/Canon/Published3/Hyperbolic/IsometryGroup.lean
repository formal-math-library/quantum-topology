/-
The group of orientation-preserving isometries of hyperbolic 3-space is PSL(2, ℂ).
-/
import Canon.Lemmas.Hyperbolic.ProjectiveLift
import Canon.Published3.Hyperbolic.OrientationCharacter

/-!
# The isometries of hyperbolic 3-space as elements of `PSL(2, ℂ)`

An isometry of hyperbolic 3-space preserves the orientation when its differential has positive
determinant.  The isometries that do so are the extensions of the Möbius transformations of the
sphere at infinity, and two matrices of `SL(2, ℂ)` give the same one exactly when they differ by a
sign.

## Main definitions

* `Published3.Hyperbolic.isometryEquiv`: the isomorphism of `PSL(2, ℂ)` with the group of
  orientation-preserving isometries.
* `Published3.Hyperbolic.toPSL`: the homomorphism to `PSL(2, ℂ)` of a group of
  orientation-preserving isometries.
-/

noncomputable section

namespace Published3.Hyperbolic

open _root_.Hyperbolic Matrix

/-- The matrices that act trivially on hyperbolic 3-space are the central ones, `1` and `-1`. -/
private theorem ker_moebius : moebius.ker = Subgroup.center (SpecialLinearGroup (Fin 2) ℂ) := by
  ext g
  rw [MonoidHom.mem_ker, moebius_eq_one_iff, ← QuotientGroup.eq_one_iff]
  exact ((Pleated.coe_eq_coe_iff 1 g).symm.trans eq_comm)

/-- The extensions of the Möbius transformations are the isometries that preserve the
orientation. -/
theorem range_moebius : moebius.range = orientationCharacter.ker := by
  ext f
  refine (mem_range_moebius_iff_det_fderiv_pos f (UpperHalfSpace.mk 0 1 one_pos)).trans ?_
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  by_contra hn
  exact absurd ((if_neg hn).symm.trans h) (by decide)

/-- **The group of orientation-preserving isometries of hyperbolic 3-space is `PSL(2, ℂ)`**: the
isomorphism that sends the class of a matrix to the isometry that extends its Möbius
transformation.

See more: purcell-hyperbolic-knot-theory p.49 -/
def isometryEquiv : ProjectiveSpecialLinearGroup (Fin 2) ℂ ≃* orientationCharacter.ker :=
  (QuotientGroup.quotientMulEquivOfEq ker_moebius.symm).trans <|
    (QuotientGroup.quotientKerEquivRange moebius).trans <| .subgroupCongr range_moebius

/-- The **homomorphism to `PSL(2, ℂ)`** of a group `Γ` of orientation-preserving isometries of
hyperbolic 3-space: an isometry is sent to the class of the matrices whose Möbius transformation it
extends.

See more: purcell-hyperbolic-knot-theory p.49 -/
def toPSL {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : Γ ≤ orientationCharacter.ker) :
    Γ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  isometryEquiv.symm.toMonoidHom.comp (Subgroup.inclusion hΓ)

end Published3.Hyperbolic
