import Canon.Other.Proofs.Lemmas.QuantumGroup.CongrModQ

/-!
# Divided powers in `f`

Their images under the skew derivations, their bar invariance and their norms.
-/

noncomputable section

open Finset

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

lemma skewDerivation_theta_pow (i : I) (n : ℕ) :
    skewDerivation i (theta (D := D) i ^ n) =
      (∑ t ∈ range n, (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ t) •
        theta i ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) = qVar ^ (-D.dot i i) := by
      rw [← zpow_natCast, ← zpow_mul, D.dot_self]
      congr 1
      ring
    rw [pow_succ', skewDerivation_mul, skewDerivation_theta, if_pos rfl, one_mul, ih, twist_theta,
      smul_mul_assoc, mul_smul_comm, smul_smul, hc, Nat.add_sub_cancel, Finset.mul_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← pow_succ', Nat.sub_add_cancel hn, sum_range_succ' _ n, pow_zero, add_smul, one_smul,
        add_comm]
      simp only [pow_succ']

lemma qNat_qVar_pow_ne_zero (i : I) (n : ℕ) : qNat (qVar ^ D.d i) (n + 1) ≠ 0 := by
  intro h
  have e := sub_inv_mul_qNat (qVar ^ D.d i) (n + 1)
  rw [h, mul_zero, eq_comm, sub_eq_zero] at e
  have e' := qVar_zpow_injective (a₁ := (D.d i : ℤ) * ((n + 1 : ℕ) : ℤ))
    (a₂ := (D.d i : ℤ) * -((n + 1 : ℕ) : ℤ))
    (Units.ext (by simpa only [zpow_mul, zpow_natCast] using e))
  have : 0 < (D.d i : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    have := D.d_pos i
    positivity
  linarith

/-- The norm of a generator is not zero. -/
lemma formWeight_ne_zero (i : I) : formWeight D i ≠ 0 := by
  have hd := D.d_pos i
  refine inv_ne_zero ?_
  simpa [← pow_mul] using one_sub_qVar_pow_ne_zero (n := D.d i * 2) (by omega)

lemma qFactorial_qVar_pow_ne_zero (i : I) (n : ℕ) : qFactorial (qVar ^ D.d i) n ≠ 0 := by
  induction n with
  | zero => simp [qFactorial_zero]
  | succ n ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero ih (qNat_qVar_pow_ne_zero i n)

/-- `e'_i θ_i^(n+1) = q_i^(-n) θ_i^(n)`. -/
lemma skewDerivation_dividedPower (i : I) (n : ℕ) :
    skewDerivation i (dividedPower (D := D) i (n + 1)) =
      (((qVar ^ D.d i) ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • dividedPower i n := by
  rw [dividedPower, dividedPower, map_smul, skewDerivation_theta_pow, smul_smul, smul_smul,
    sum_range_zpow_eq, qFactorial_succ, Nat.add_sub_cancel,
    show (1 - ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) by push_cast; ring]
  congr 1
  have := qNat_qVar_pow_ne_zero (D := D) i n
  field_simp

/-- `e'_i (θ_i^(n+1) u) = q_i^(-n) θ_i^(n) u` if `e'_i u = 0`. -/
lemma skewDerivation_dividedPower_mul {i : I} {u : NegativeHalf D} (hu : skewDerivation i u = 0)
    (n : ℕ) :
    skewDerivation i (dividedPower i (n + 1) * u) =
      (((qVar ^ D.d i) ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (dividedPower i n * u) := by
  rw [skewDerivation_mul, hu, mul_zero, add_zero, skewDerivation_dividedPower, smul_mul_assoc]

lemma theta_mul_dividedPower (i : I) (n : ℕ) :
    theta i * dividedPower (D := D) i n =
      qNat (qVar ^ D.d i) (n + 1) • dividedPower i (n + 1) := by
  rw [dividedPower, dividedPower, mul_smul_comm, ← pow_succ', smul_smul, qFactorial_succ]
  congr 1
  have := qNat_qVar_pow_ne_zero (D := D) i n
  field_simp

lemma bar_dividedPower (i : I) (n : ℕ) :
    bar (dividedPower (D := D) i n) = dividedPower i n := by
  rw [dividedPower, bar_smul, map_pow, bar_theta, map_inv₀,
    show barQ (qFactorial (qVar ^ D.d i) n) = qFactorial (qVar ^ D.d i) n from ?_]
  rw [show barQ (qFactorial (qVar ^ D.d i) n) =
      (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) (qFactorial (qVar ^ D.d i) n) from rfl,
    map_qFactorial, ← qFactorial_inv (qVar ^ D.d i)]
  congr 1
  ext
  simp [← inv_pow]

/-- The norm of a divided power lies in `1 + q ℤ[[q]]`. -/
lemma isCongrModQ_form_dividedPower (i : I) (n : ℕ) :
    IsCongrModQ (form D (dividedPower i n) (dividedPower i n)) 1 := by
  induction n with
  | zero => simpa [dividedPower, qFactorial_zero] using isCongrModQ_one
  | succ n ih =>
    have hn := qNat_qVar_pow_ne_zero (D := D) i n
    have e : dividedPower i (n + 1) =
        (qNat (qVar ^ D.d i) (n + 1))⁻¹ • (theta i * dividedPower (D := D) i n) := by
      rw [theta_mul_dividedPower, smul_smul, inv_mul_cancel₀ hn, one_smul]
    nth_rw 1 [e]
    rw [map_smul, LinearMap.smul_apply, form_theta_mul, skewDerivation_dividedPower, map_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
    have key : IsCongrModQ ((qNat (qVar ^ D.d i) (n + 1))⁻¹ * formWeight D i *
        (((qVar ^ D.d i) ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) 1 := by
      have hd := D.d_pos i
      have h2 := one_sub_qVar_pow_ne_zero (n := 2 * D.d i) (by omega)
      have := isCongrModQ_of_mul
        (x := (qNat (qVar ^ D.d i) (n + 1))⁻¹ * formWeight D i *
          (((qVar ^ D.d i) ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))
        (1 - Polynomial.X ^ (2 * D.d i * (n + 1))) 1
        (by simp [hd.ne', Polynomial.coeff_X_pow]) ?_
      · simpa using this
      have hs := sub_inv_mul_qNat (qVar ^ D.d i) (n + 1)
      simp only [formWeight, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, coe_qVar, ← pow_mul] at hs ⊢
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
        map_sub, map_one, map_pow, RatFunc.algebraMap_X]
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have h2' : (1 : RatFunc ℚ) - RatFunc.X ^ (D.d i * 2) ≠ 0 := by rwa [mul_comm]
      field_simp at hs ⊢
      have hs' : (1 - RatFunc.X ^ (D.d i * 2)) * qNat (qVar ^ D.d i) (n + 1) *
          RatFunc.X ^ (D.d i * n) = 1 - RatFunc.X ^ (D.d i * 2 * (n + 1)) :=
        mul_left_cancel₀ (pow_ne_zero (D.d i) hX) (by linear_combination -hs)
      linear_combination -hs'
    simpa using isCongrModQ_mul key ih

end Canon.NegativeHalf

end
