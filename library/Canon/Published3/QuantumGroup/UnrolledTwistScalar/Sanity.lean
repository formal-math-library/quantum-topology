/-
Tests for the scalar of the twist on the typical modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.UnrolledTwistScalar
import Canon.QuantumGroup.UnrolledTwist
import Canon.Lemmas.CGP.KirbyColor

/-!
# Tests for `Published3.UnrolledSl2.twistScalar`
-/

namespace Published3

namespace UnrolledSl2

open CategoryTheory QuantumGroup QuantumGroup.UnrolledSl2

/-- The twist of the category of weight modules acts on `V_α` as the scalar `θ_α`. -/
theorem twist_app_typicalModule (r : ℕ) [NeZero r] (α : ℂ) :
    (WeightModuleB.twist r).hom.app (typicalModule r α) = twistScalar r α • 𝟙 (typicalModule r α) :=
  WeightModuleB.hom_app_typicalModule_eq_smul (WeightModuleB.twist r)
    (fun W w => (WeightModuleB.ribbonOperatorEquiv W).apply_symm_apply w) α

/-- The scalars of `V_α` and of its dual `V_(-α)` agree. -/
theorem twistScalar_neg (r : ℕ) (α : ℂ) : twistScalar r (-α) = twistScalar r α := by
  rw [twistScalar, neg_sq, twistScalar]

/-- The scalar is `1` at `α = r - 1`. -/
theorem twistScalar_sub_one (r : ℕ) : twistScalar r (r - 1) = 1 := by
  rw [twistScalar, sub_self, zero_div, CGP.QPow.zero]

/-- For `r = 2`, where `q = i`, the scalar of `V_0` is a square root of `q⁻¹ = -i`. -/
theorem twistScalar_two_zero_sq : twistScalar 2 0 ^ 2 = -Complex.I := by
  rw [twistScalar, CGP.qPow, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * ((0 ^ 2 - (((2 : ℕ) : ℂ) - 1) ^ 2) / 2) / (2 : ℕ)) =
      -(Real.pi / 2 * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The scalars of `V_α` and `V_(α + 2 r)` differ by the factor `q ^ (2 r α)`. -/
theorem twistScalar_add_two_mul (r : ℕ) [NeZero r] (α : ℂ) :
    twistScalar r (α + 2 * r) = CGP.qPow r (2 * r * α) * twistScalar r α := by
  have h : CGP.qPow r (2 * r * (r : ℤ)) = 1 :=
    (WeightModuleB.qPow_eq_one_iff (NeZero.ne r) _).2 ⟨r, rfl⟩
  rw [twistScalar, twistScalar, ← CGP.QPow.add, ← one_mul (CGP.qPow r (2 * r * α + _)), ← h,
    ← CGP.QPow.add]
  refine CGP.QPow.congr r ?_
  push_cast
  ring

end UnrolledSl2

end Published3
