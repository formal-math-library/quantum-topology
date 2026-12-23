import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.EncirclingSkein
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureFunctional
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.EncircledStates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Values of the picture functional

At the empty skein the functional is the Gram matrix `!![δ², δ; δ, δ²]` of the two states, where
`δ = -(A² + A⁻²)`. At the circle round two punctures its diagonal is `δ³, μ²δ`, where
`μ = -(A⁴ + A⁻⁴)`. At a parameter with `A⁴` of order at least four the first is invertible and
the second is no multiple of it.

## Main results

* `Canon.FourPuncturedSphere.isUnit_pictureFunctional_one`;
* `Canon.FourPuncturedSphere.exists_pictureFunctional_ne_smul`.
-/

noncomputable section

open Set Matrix
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

open QuantumRep Skein Skein.PlanePicture

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- At the empty skein the functional is the bracket of the closures. -/
theorem pictureFunctional_one_apply (i j : Fin 2) :
    pictureFunctional A 1 i j = SpaceBracket.spaceBracket A
      (SkeinModule.mk (standardOrientation 3) R A (closureLink i j)) := by
  rw [pictureFunctional_apply]
  refine congrArg _ ((SkeinModule.unionMap_mk ..).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
  rw [FramedLink.support_union, FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- The diagonal at the empty skein. -/
theorem pictureFunctional_one_diag (i : Fin 2) :
    pictureFunctional A 1 i i = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 2 :=
  (pictureFunctional_one_apply A i i).trans (spaceBracket_closedState (support_closureLink i i))

/-- Off the diagonal at the empty skein. -/
theorem pictureFunctional_one_of_ne {i j : Fin 2} (hij : i ≠ j) :
    pictureFunctional A 1 i j = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) :=
  (pictureFunctional_one_apply A i j).trans
    (spaceBracket_closedState_of_ne hij (support_closureLink i j))

/-- The first state at the circle round two punctures. -/
theorem pictureFunctional_encircling_zero :
    pictureFunctional A (SkeinAlgebra.mk _ R A encirclingCurve.flatLift) 0 0 =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ 3 := by
  obtain ⟨L, hL, e⟩ := exists_link_unionMap_encircling (A := A) (closureLink 0 0)
    (disjoint_closureLink 0 0)
  rw [support_closureLink] at hL
  refine ((pictureFunctional_apply A _ _ _).trans (congrArg _ e)).trans ?_
  exact spaceBracket_encircled_pairs hL

/-- The second state at the circle round two punctures. -/
theorem pictureFunctional_encircling_one :
    pictureFunctional A (SkeinAlgebra.mk _ R A encirclingCurve.flatLift) 1 1 =
      (-((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4)) ^ 2 * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) := by
  obtain ⟨L, hL, e⟩ := exists_link_unionMap_encircling (A := A) (closureLink 1 1)
    (disjoint_closureLink 1 1)
  rw [support_closureLink] at hL
  refine ((pictureFunctional_apply A _ _ _).trans (congrArg _ e)).trans ?_
  have h := collarHeight_mem (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact spaceBracket_encircled_nested (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) hL

variable {A : ℂˣ} {r : ℕ}

/-- At a parameter with `A⁴` of order `r` at least four, small powers of `A⁴` are not one. -/
theorem parameter_pow_ne_one (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) {n : ℕ} (h0 : 0 < n)
    (hn : n < 4) : (A : ℂ) ^ (4 * n) ≠ 1 := fun h =>
  hA.pow_ne_one_of_pos_of_lt h0.ne' (hn.trans_le hr)
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, h,
      Units.val_one]))

/-- The value of a circle does not vanish. -/
theorem circleValue_ne_zero (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) :
    -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) ≠ 0 := fun h => by
  refine parameter_pow_ne_one hA hr two_pos (by norm_num) ?_
  have e : (A : ℂ) * ↑A⁻¹ = 1 := A.mul_inv
  have e' : (A : ℂ) ^ 4 = -1 := by
    linear_combination -(A : ℂ) ^ 2 * h - ((A : ℂ) * ↑A⁻¹ + 1) * e
  linear_combination ((A : ℂ) ^ 4 - 1) * e'

/-- **The Gram matrix of the states is invertible.** -/
theorem isUnit_pictureFunctional_one (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) :
    IsUnit (pictureFunctional A 1) := by
  rw [isUnit_iff_isUnit_det, det_fin_two, pictureFunctional_one_diag, pictureFunctional_one_diag,
    pictureFunctional_one_of_ne A (show (0 : Fin 2) ≠ 1 by decide),
    pictureFunctional_one_of_ne A (show (1 : Fin 2) ≠ 0 by decide), isUnit_iff_ne_zero]
  set d := -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) with hd
  rw [show d ^ 2 * d ^ 2 - d * d = d ^ 2 * (d ^ 2 - 1) by ring]
  refine mul_ne_zero (pow_ne_zero _ (circleValue_ne_zero hA hr)) fun h => ?_
  refine parameter_pow_ne_one hA hr three_pos (by norm_num) ?_
  have e : (A : ℂ) * ↑A⁻¹ = 1 := A.mul_inv
  have e' : (A : ℂ) ^ 8 + (A : ℂ) ^ 4 + 1 = 0 := by
    rw [hd] at h
    linear_combination (A : ℂ) ^ 4 * h -
      (2 * (A : ℂ) ^ 4 * ((A : ℂ) * ↑A⁻¹ + 1) +
        ((A : ℂ) * ↑A⁻¹) ^ 3 + ((A : ℂ) * ↑A⁻¹) ^ 2 + (A : ℂ) * ↑A⁻¹ + 1) * e
  linear_combination ((A : ℂ) ^ 4 - 1) * e'

/-- **The circle round two punctures is seen to be no scalar.** -/
theorem exists_pictureFunctional_ne_smul (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) :
    ∃ x, ∀ c : ℂ, pictureFunctional A x ≠ c • pictureFunctional A 1 := by
  refine ⟨SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift, fun c h => ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  rw [Matrix.smul_apply, pictureFunctional_one_diag, smul_eq_mul] at h0 h1
  rw [pictureFunctional_encircling_zero] at h0
  rw [pictureFunctional_encircling_one] at h1
  set a := (A : ℂ)
  set b := (↑A⁻¹ : ℂ)
  have hd := circleValue_ne_zero hA hr
  have hc : c = -(a ^ 2 + b ^ 2) :=
    mul_right_cancel₀ (pow_ne_zero 2 hd) (h0.symm.trans (pow_succ' _ _))
  subst hc
  have h2 : (-(a ^ 4 + b ^ 4)) ^ 2 = (-(a ^ 2 + b ^ 2)) ^ 2 :=
    mul_right_cancel₀ hd (h1.trans (mul_comm _ _))
  have e : a * b = 1 := A.mul_inv
  have e' : (a ^ 12 - 1) * (a ^ 4 - 1) = 0 := by
    have e2 := congrArg (fun x => a ^ 8 * x) h2
    have e3 : ∀ n, a ^ n * b ^ n = 1 := fun n => by rw [← mul_pow, e, one_pow]
    linear_combination e2 - 2 * a ^ 8 * (e3 4) - (e3 8) + 2 * a ^ 8 * (e3 2) + a ^ 4 * (e3 4)
  rcases mul_eq_zero.1 e' with e' | e'
  · exact parameter_pow_ne_one hA hr three_pos (by norm_num) (sub_eq_zero.1 e')
  · exact parameter_pow_ne_one hA hr one_pos (by norm_num) (sub_eq_zero.1 e')

end Canon.FourPuncturedSphere

end
