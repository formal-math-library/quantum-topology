import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistTermBound

/-!
# The prefactor of the twist

A summand of the twist at the deformation `z = x₀ + i v` whose displaced arguments are in range is
one constant times the exponential of the exponent of level `c` at the centre of its cell moved by
`z / c`.  The modulus of the constant holds the values at the starting points of the symbols, so
every summand is at most that modulus times the exponential of `c` times the periodic real value
and of a cost without them.

## Main definitions

* `VolumeConjecture.Expansion.DilogData.twistPrefactor`: the constant.
* `VolumeConjecture.Expansion.DilogTerm.prefactorSlack`: the cost of a symbol in its modulus.
* `VolumeConjecture.Expansion.DilogData.twistCost`: the cost of a summand.

## Main results

* `VolumeConjecture.ModularityAux.twistSummand_eq`: the summands in range.
* `VolumeConjecture.ModularityAux.le_log_norm_twistPrefactor`: the modulus of the constant.
* `VolumeConjecture.ModularityAux.norm_twistSummand_le_prefactor`: every summand.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.Expansion

open ModularityAux

variable {n : ℕ}

/-- The factor of a symbol in the prefactor of the twist at the argument `A`. -/
def DilogTerm.twistFactor (T : DilogTerm n) (c : ℕ) (A : ℂ) : ℂ :=
  (1 - exp (2 * π * I * A / c) ^ c) ^ (-T.atN) /
      twistProduct (root c) (exp (2 * π * I * A / c)) 0 (T.offset - T.atN) *
    exp (qdilog c ((1 / 2 + A) / c) - c * dilog (1 / 2))

/-- The constant of the twist at the deformation `z`. -/
def DilogData.twistPrefactor (D : DilogData n) (c : ℕ) (z : Fin n → ℂ) : ℂ :=
  (∏ j, (D.term j).twistFactor c ((D.term j).arg z) ^ (D.term j).sign) *
    exp (-(2 * π * I / c * D.phase c z))

/-- The cost of a symbol in the modulus of the prefactor at the argument `A`. -/
def DilogTerm.prefactorSlack (T : DilogTerm n) (A : ℂ) : ℝ :=
  (T.sign : ℝ) * ((T.atN : ℝ) + if T.offset < T.atN then (-1 : ℝ) else 0) *
      Real.log (2 * ‖Complex.sin (π * A)‖) -
    (T.sign : ℝ) * π * A.im * T.atN +
    |(T.sign : ℝ)| * (π * |A.im| * |((T.offset - T.atN : ℤ) : ℝ)| / 32) +
    (if T.offset = T.atN then 0
      else max ((T.sign : ℝ) * cycleUpper A) ((T.sign : ℝ) * cycleLower A)) +
    |(T.sign : ℝ)| * (π / 20 * Real.exp (π * |A.im| / 32) + π * |A.im|)

/-- The cost of a summand of the twist relative to the prefactor, at the deformation
`x₀ + i v`. -/
def DilogData.twistCost (D : DilogData n) (x₀ v : Fin n → ℝ) (c : ℕ) : ℝ :=
  ∑ j, ((D.term j).slack c + (D.term j).twistSlack ((D.term j).arg (complexPoint x₀ v)) +
      (D.term j).prefactorSlack ((D.term j).arg (complexPoint x₀ v))) +
    ∑ i, max 0 (D.twistSlope v i) +
    (-(2 * π * ∑ i, (D.linN i : ℝ) * v i) + 2 * π * |(∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i) *
      x₀ l) * v i) + ∑ i, (D.lin i : ℝ) * v i| / 32)

end VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {c : ℕ} {x₀ v : Fin n → ℝ}

/-- The factor of a symbol is not zero. -/
theorem twistFactor_ne_zero (T : DilogTerm n) (hc : 0 < c) {A : ℂ} (h0 : 0 < A.re)
    (h1 : A.re < 1) : T.twistFactor c A ≠ 0 :=
  mul_ne_zero (div_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 (exp_pow_ne_one hc h0 h1).symm))
    (twistProduct_ne_zero (isPrimitiveRoot_root hc.ne') (exp_pow_ne_one hc h0 h1) _ _))
    (exp_ne_zero _)

/-- A symbol of a summand in range. -/
theorem twistProduct_eq_twistFactor_mul (T : DilogTerm n) (hc : 0 < c) {z : Fin n → ℂ}
    (h0 : 0 < (T.arg z).re) (h1 : (T.arg z).re < 1) {σ : Fin n → ℤ}
    (hlo : 1 / (2 * (c : ℝ)) ≤ T.realArg (fun i => ((σ i : ℝ) + 1 / 2 + (z i).re) / c) +
      T.shift.re / c)
    (hhi : T.realArg (fun i => ((σ i : ℝ) + 1 / 2 + (z i).re) / c) + T.shift.re / c ≤
      1 - 1 / (2 * (c : ℝ))) :
    twistProduct (root c) (∏ i, exp (2 * π * I * z i / c) ^ T.coeff i) T.offset
        (∑ i, T.coeff i * σ i) =
      T.twistFactor c (T.arg z) * exp (-(qdilog c
        (T.arg (fun i => ((σ i : ℂ) + 1 / 2 + z i) / c) + T.shift / c) - c * dilog (1 / 2))) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hζ : IsPrimitiveRoot (root c) c := isPrimitiveRoot_root hc.ne'
  set A := T.arg z with hA
  have hw := exp_pow_ne_one hc h0 h1
  set ρ := ∑ i, T.coeff i * σ i with hρ
  set M : ℤ := T.offset - T.atN + ρ + (c : ℤ) * T.atN with hM
  have harg : T.arg (fun i => ((σ i : ℂ) + 1 / 2 + z i) / c) + T.shift / c =
      ((M : ℂ) + 1 / 2 + A) / c := by
    simp only [hA, hM, hρ, DilogTerm.arg, DilogTerm.shift, mul_div_assoc', mul_add]
    push_cast
    simp only [sum_add_distrib, ← sum_div, ← sum_mul]
    field_simp
    ring
  have hre : T.realArg (fun i => ((σ i : ℝ) + 1 / 2 + (z i).re) / c) + T.shift.re / c =
      ((M : ℝ) + 1 / 2 + A.re) / c := by
    have h := congrArg re harg
    simpa [DilogTerm.arg, DilogTerm.realArg, Complex.div_natCast_re] using h
  rw [hre] at hlo hhi
  rw [div_le_div_iff₀ (by positivity) hcR] at hlo
  rw [le_sub_iff_add_le, show ((M : ℝ) + 1 / 2 + A.re) / c + 1 / (2 * c) =
    ((M : ℝ) + 1 + A.re) / c by field_simp; ring, div_le_one hcR] at hhi
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) < M + 1 := by nlinarith
    have : (0 : ℤ) < M + 1 := by exact_mod_cast this
    omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hM0
  have hm2 : m + 2 ≤ c := by
    have : (M : ℝ) + 1 < c := by linarith
    rw [hm] at this
    have : m + 1 < c := by exact_mod_cast this
    omega
  rw [prod_exp_coordinates, twistProduct_mul_zpow (hζ.ne_zero hc.ne'), ← hA, ← sub_eq_add_neg,
    harg, hm]
  set w := exp (2 * π * I * A / c) with hwdef
  have hsplit : twistProduct (root c) w 0 (T.offset - T.atN + ρ) =
      twistProduct (root c) w 0 (T.offset - T.atN) *
        twistProduct (root c) w (T.offset - T.atN) ρ := by
    simpa using twistProduct_add hζ hw 0 (T.offset - T.atN) ρ
  have hperiod : twistProduct (root c) w 0 (T.offset - T.atN + ρ) =
      twistProduct (root c) w 0 M * (1 - w ^ c) ^ (-T.atN) := by
    rw [show T.offset - T.atN + ρ = M + (c : ℤ) * (-T.atN) by rw [hM]; ring,
      twistProduct_add hζ hw, twistProduct_mul_order hζ hc hw]
  rw [hm, twistProduct_eq_exp_qdilog hc h0 h1 hm2] at hperiod
  have hne := twistProduct_ne_zero hζ hw 0 (T.offset - T.atN)
  rw [DilogTerm.twistFactor, ← hwdef, mul_assoc, ← exp_add, div_mul_eq_mul_div, eq_div_iff hne,
    mul_comm _ (twistProduct (root c) w 0 _), ← hsplit, hperiod, mul_comm]
  congr 2
  push_cast
  ring

/-- **A summand of the twist in range** is the prefactor times the exponential of the exponent at
the centre of its cell moved by `z / c`. -/
theorem twistSummand_eq (hD : HasRootPhase D) (hc : 0 < c) {z : Fin n → ℂ}
    (hz : ∀ j, 0 < ((D.term j).arg z).re ∧ ((D.term j).arg z).re < 1) {σ : Fin n → ℤ}
    (hrange : ∀ j, (D.term j).realArg (fun i => ((σ i : ℝ) + 1 / 2 + (z i).re) / c) +
      (D.term j).shift.re / c ∈ Set.Icc (1 / (2 * (c : ℝ))) (1 - 1 / (2 * (c : ℝ)))) :
    twistSummand D (root c) (fun i => exp (2 * π * I * z i / c)) σ =
      D.twistPrefactor c z *
        exp (D.exponent c fun i => complexPoint (cellCenter c σ) 0 i + z i / c) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  obtain ⟨hp, hs⟩ := hD σ
  have hp' := congrArg (fun r : ℚ => (r : ℂ)) hp
  have hs' := congrArg (fun r : ℚ => (r : ℂ)) hs
  have hsl : ∀ i, (slopeExponent D σ i : ℂ) = ∑ l, ((D.quad i l : ℂ) + D.quad l i) * σ l :=
    fun i => by
      have h := congrArg (fun r : ℚ => (r : ℂ)) (slopeExponent_cast hD σ i)
      push_cast at h
      exact h
  push_cast at hp' hs'
  have hpoint : (fun i => complexPoint (cellCenter c σ) 0 i + z i / c) =
      fun i => ((σ i : ℂ) + 1 / 2 + z i) / c := by
    funext i
    simp [cellCenter]
    field_simp
  have hshifted : (fun i => (c : ℂ) * (((σ i : ℂ) + 1 / 2 + z i) / c) - 1 / 2) =
      fun i => (σ i : ℂ) + z i := by
    funext i
    field_simp
    ring
  have hphase : (-1 : ℂ) ^ signExponent D σ * root c ^ powerExponent D σ *
      (∏ i, exp (2 * π * I * z i / c) ^ slopeExponent D σ i) =
      exp (2 * π * I / c * D.phase c (fun i => (σ i : ℂ) + z i) -
        2 * π * I / c * D.phase c z) := by
    rw [← exp_pi_mul_I, root]
    simp only [← exp_int_mul, ← exp_sum, ← exp_add]
    congr 1
    rw [hp', hs']
    have hq : ∀ f : Fin n → Fin n → ℂ, (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := fun f => sum_comm
    simp only [hsl, DilogData.phase, add_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
    rw [hq fun i l => (D.quad l i : ℂ) * (σ l : ℂ) * (2 * π * I * z i / c)]
    field_simp
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring
  rw [hpoint, DilogData.exponent, hshifted, twistSummand, hphase, DilogData.twistPrefactor,
    prod_congr rfl fun j _ => by
      rw [twistProduct_eq_twistFactor_mul (D.term j) hc (hz j).1 (hz j).2 (hrange j).1 (hrange j).2,
        mul_zpow, ← exp_int_mul],
    prod_mul_distrib, ← exp_sum]
  simp only [mul_neg, sum_neg_distrib, exp_add, exp_sub, exp_neg]
  ring

/-- The modulus of the factor of one symbol against the value at its starting point. -/
theorem le_sign_mul_log_norm_twistFactor (T : DilogTerm n) (hc : 32 ≤ c)
    (h0 : 0 < T.realArg x₀) (h1 : T.realArg x₀ < 1) (hoff : |T.offset - T.atN| < (c : ℤ)) :
    T.twistStart x₀ c - T.prefactorSlack (T.arg (complexPoint x₀ v)) ≤
      (T.sign : ℝ) * Real.log ‖T.twistFactor c (T.arg (complexPoint x₀ v))‖ := by
  have hc0 : 0 < c := by omega
  have hc' : (32 : ℝ) ≤ c := by exact_mod_cast hc
  have hcR : (0 : ℝ) < c := by linarith
  have hA := T.arg_complexPoint x₀ v
  set A := T.arg (complexPoint x₀ v)
  have hre : A.re = T.realArg x₀ := by rw [hA]; simp
  have him : A.im = T.dir v := by rw [hA]; simp
  have hζ : IsPrimitiveRoot (root c) c := isPrimitiveRoot_root hc0.ne'
  have hw := exp_pow_ne_one (A := A) hc0 (hre ▸ h0) (hre ▸ h1)
  have hsin : 0 < ‖Complex.sin (π * A)‖ := by
    refine lt_of_lt_of_le ?_ (abs_sin_re_le_norm_sin _)
    rw [show ((π : ℂ) * A).re = π * T.realArg x₀ by simp [hre]]
    exact abs_pos.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne'
  have hone : Real.log ‖1 - exp (2 * π * I * A / c) ^ c‖ =
      Real.log (2 * ‖Complex.sin (π * A)‖) - π * A.im := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc0.ne'), norm_one_sub_exp_two_pi,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hq : (T.offset - T.atN) / (c : ℤ) = if T.offset < T.atN then -1 else 0 := by
    obtain ⟨o1, o2⟩ := abs_lt.1 hoff
    split_ifs with h
    · refine le_antisymm ?_ ((Int.le_ediv_iff_mul_le (by omega)).2 (by omega))
      have : (T.offset - T.atN) / (c : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos (by omega) (by omega)
      omega
    · exact Int.ediv_eq_zero_of_lt (by omega) o2
  -- the endpoint
  set t := (1 / 2 + T.realArg x₀) / (c : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / 2 := by rw [ht, div_lt_iff₀ hcR]; linarith
  have hsint : 1 / (c : ℝ) ≤ Real.sin (π * t) := by
    have h : 2 / π * (π * t) ≤ Real.sin (π * t) :=
      Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
    rw [show 2 / π * (π * t) = 2 * t by field_simp] at h
    refine le_trans ?_ h
    rw [ht, mul_div_assoc', div_le_div_iff_of_pos_right hcR]
    linarith
  have hend := abs_re_qdilog_sub_le hc (a := t) (b := t) (y := 0) (y' := A.im / c)
    (Y := |A.im| / c) (L := Real.log (c / 2)) ⟨ht0, by linarith⟩ ⟨ht0, by linarith⟩
    (by rw [abs_div, abs_of_pos hcR])
    (Real.log_le_log two_pos (by linarith))
    (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div,
      show (2 : ℝ) / c = 2 * (1 / c) by ring]; linarith)
    (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div,
      show (2 : ℝ) / c = 2 * (1 / c) by ring]; linarith)
  simp only [ofReal_zero, zero_mul, add_zero, sub_self, abs_zero, mul_zero, sub_zero] at hend
  rw [Canon.FiveTwo.re_dilog_real ht0 (by linarith) |> sub_eq_iff_eq_add.1, dilog_half,
    show (π * I / 24 : ℂ).re = 0 by simp, add_zero] at hend
  rw [Real.exp_add, Real.exp_log (by positivity), abs_div, abs_of_pos hcR,
    show π * (Real.exp (π * (|A.im| / c)) * (c / 2)) / (10 * c) =
      π / 20 * Real.exp (π * (|A.im| / c)) by field_simp; ring,
    show c * π * (|A.im| / c) = π * |A.im| by field_simp] at hend
  have hexp : Real.exp (π * (|A.im| / c)) ≤ Real.exp (π * |A.im| / 32) := by
    rw [Real.exp_le_exp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hc'
  have hE : |(qdilog c ((1 / 2 + A) / c)).re - c * (lobachevsky (π * t) / π)| ≤
      π / 20 * Real.exp (π * |A.im| / 32) + π * |A.im| := by
    rw [show (1 / 2 + A) / (c : ℂ) = (t : ℂ) + ((A.im / c : ℝ) : ℂ) * I by
      rw [ht]; conv_lhs => rw [← re_add_im A, hre]
      push_cast; ring]
    refine hend.trans (add_le_add (mul_le_mul_of_nonneg_left hexp (by positivity)) le_rfl)
  have hX := log_norm_twistProduct_mem hc (hre ▸ h0) (hre ▸ h1) (T.offset - T.atN)
  rw [hre, hq, Set.mem_Icc] at hX
  set X := Real.log ‖twistProduct (root c) (exp (2 * π * I * A / c)) 0 (T.offset - T.atN)‖
  have hlog : Real.log ‖T.twistFactor c A‖ =
      -(T.atN : ℝ) * (Real.log (2 * ‖Complex.sin (π * A)‖) - π * A.im) - X +
        (qdilog c ((1 / 2 + A) / c)).re := by
    rw [DilogTerm.twistFactor, norm_mul, norm_div, Real.log_mul (div_ne_zero
      (norm_ne_zero_iff.2 (zpow_ne_zero _ (sub_ne_zero.2 hw.symm)))
      (norm_ne_zero_iff.2 (twistProduct_ne_zero hζ hw _ _))) (norm_ne_zero_iff.2 (exp_ne_zero _)),
      Real.log_div (norm_ne_zero_iff.2 (zpow_ne_zero _ (sub_ne_zero.2 hw.symm)))
      (norm_ne_zero_iff.2 (twistProduct_ne_zero hζ hw _ _)), norm_zpow, Real.log_zpow, hone,
      norm_exp, Real.log_exp, dilog_half]
    simp [X]
  set ε : ℝ := (T.sign : ℝ)
  set q : ℝ := if T.offset < T.atN then (-1 : ℝ) else 0
  have hqr : ((if T.offset < T.atN then (-1 : ℤ) else 0 : ℤ) : ℝ) = q := by
    simp only [q]; split_ifs <;> simp
  rw [hqr] at hX
  set Y := X +
      c * (lobachevsky (π * ((((T.offset - T.atN : ℤ) : ℝ) + 1 / 2 + T.realArg x₀) / c)) / π
        - lobachevsky (π * t) / π) + π * A.im * ((T.offset - T.atN : ℤ) : ℝ) / c -
      q * Real.log (2 * ‖Complex.sin (π * A)‖) with hY
  have hY' : ε * Y ≤ if T.offset = T.atN then 0
      else max (ε * cycleUpper A) (ε * cycleLower A) := by
    split_ifs with h
    · have : Y = 0 := by
        simp [hY, X, q, h, twistProduct_zero, ht]
      rw [this, mul_zero]
    · rcases le_total 0 ε with he | he
      · exact (mul_le_mul_of_nonneg_left hX.2 he).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_left hX.1 he).trans (le_max_right _ _)
  set E := (qdilog c ((1 / 2 + A) / c)).re - c * (lobachevsky (π * t) / π) with hEdef
  have hE' : -(|ε| * (π / 20 * Real.exp (π * |A.im| / 32) + π * |A.im|)) ≤ ε * E := by
    refine le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  have hlin : -(|ε| * (π * |A.im| * |((T.offset - T.atN : ℤ) : ℝ)| / 32)) ≤
      ε * (π * A.im * ((T.offset - T.atN : ℤ) : ℝ) / c) := by
    refine le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hcR, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hc') (abs_nonneg _)
  have e : ε * Real.log ‖T.twistFactor c A‖ = T.twistStart x₀ c -
      (ε * ((T.atN : ℝ) + q) * Real.log (2 * ‖Complex.sin (π * A)‖) - ε * π * A.im * T.atN +
        ε * Y - ε * (π * A.im * ((T.offset - T.atN : ℤ) : ℝ) / c) - ε * E) := by
    rw [hlog, DilogTerm.twistStart, hY, hEdef]
    ring
  rw [e, DilogTerm.prefactorSlack]
  linarith

/-- The prefactor is not zero. -/
theorem twistPrefactor_ne_zero (hc : 0 < c)
    (hx : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    D.twistPrefactor c (complexPoint x₀ v) ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _
    (twistFactor_ne_zero _ hc (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).1)
      (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).2))) (exp_ne_zero _)

/-- **The modulus of the prefactor.** -/
theorem le_log_norm_twistPrefactor (hc : 32 ≤ c)
    (hx : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hoff : ∀ j, |(D.term j).offset - (D.term j).atN| < (c : ℤ)) :
    ∑ j, ((D.term j).twistStart x₀ c -
        (D.term j).prefactorSlack ((D.term j).arg (complexPoint x₀ v))) -
      (-(2 * π * ∑ i, (D.linN i : ℝ) * v i) + 2 * π * |(∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i) *
        x₀ l) * v i) + ∑ i, (D.lin i : ℝ) * v i| / 32) ≤
      Real.log ‖D.twistPrefactor c (complexPoint x₀ v)‖ := by
  have hc0 : 0 < c := by omega
  have hc' : (32 : ℝ) ≤ c := by exact_mod_cast hc
  have hne : ∀ j, (D.term j).twistFactor c ((D.term j).arg (complexPoint x₀ v)) ≠ 0 := fun j =>
    twistFactor_ne_zero _ hc0 (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).1)
      (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).2)
  rw [DilogData.twistPrefactor, norm_mul, Real.log_mul
      (norm_ne_zero_iff.2 (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hne j)))
      (norm_ne_zero_iff.2 (exp_ne_zero _)), norm_prod,
    Real.log_prod fun j _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (hne j)), norm_exp, Real.log_exp,
    sub_eq_add_neg (∑ j, _)]
  refine add_le_add (sum_le_sum fun j _ => ?_) ?_
  · rw [norm_zpow, Real.log_zpow]
    exact le_sign_mul_log_norm_twistFactor _ hc (hx j).1 (hx j).2 (hoff j)
  · have e : (-(2 * π * I / c * D.phase c (complexPoint x₀ v))).re =
        2 * π * (∑ i, (D.linN i : ℝ) * v i) +
          2 * π * ((∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i) * x₀ l) * v i) +
            ∑ i, (D.lin i : ℝ) * v i) / c := by
      rw [show 2 * π * I / c * D.phase c (complexPoint x₀ v) =
        ((2 * π / c : ℝ) : ℂ) * (I * D.phase c (complexPoint x₀ v)) by push_cast; ring]
      simp only [neg_re, re_ofReal_mul, I_mul_re, mul_neg, neg_neg, DilogData.phase, add_im,
        D.im_sum_quad]
      simp only [im_sum, mul_im, add_re, add_im, mul_re, natCast_re, natCast_im, ratCast_re,
        ratCast_im, complexPoint_apply, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
        mul_one, add_zero, zero_add, sub_zero, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      field_simp
      ring
    rw [e]
    set Z := (∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i) * x₀ l) * v i) +
      ∑ i, (D.lin i : ℝ) * v i
    have h : |2 * π * Z / c| ≤ 2 * π * |Z| / 32 := by
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hc'
    linarith [(abs_le.1 h).1]

/-- **Every summand of the twist** is at most the modulus of the prefactor times the exponential
of `c` times the periodic real value and of the cost. -/
theorem norm_twistSummand_le_prefactor (hD : HasRootPhase D) (hc : 32 ≤ c)
    (hx : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hshift : ∀ j, |(D.term j).shift.re| ≤ c)
    (hoff : ∀ j, |(D.term j).offset - (D.term j).atN| < (c : ℤ)) {σ : Fin n → ℤ}
    (hσ : ∀ i, σ i ∈ Finset.Ico (0 : ℤ) c) :
    ‖twistSummand D (root c) (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) σ‖ ≤
      ‖D.twistPrefactor c (complexPoint x₀ v)‖ *
        Real.exp (c * D.realValue (fun i => Int.fract (((σ i : ℝ) + 1 / 2 + x₀ i) / c)) +
          D.twistCost x₀ v c) := by
  have hc0 : 0 < c := by omega
  have hK : 0 < ‖D.twistPrefactor c (complexPoint x₀ v)‖ :=
    norm_pos_iff.2 (twistPrefactor_ne_zero hc0 hx)
  refine (norm_twistSummand_le hD hc hx hshift hσ).trans ?_
  rw [← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp, DilogData.twistCost]
  have := le_log_norm_twistPrefactor (v := v) hc hx hoff
  simp only [sum_add_distrib, sum_sub_distrib] at this ⊢
  linarith

end VolumeConjecture.ModularityAux

end
