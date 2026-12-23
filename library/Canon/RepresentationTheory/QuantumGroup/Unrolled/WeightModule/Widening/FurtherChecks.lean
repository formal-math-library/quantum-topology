import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

namespace QuantumSl2.FurtherChecks

open Complex Polynomial Finset QuantumSl2

/-- The bracket `{x} = q^x − q^{−x}` vanishes exactly on `rℤ` (`r ≠ 0`).
See more: bcgp-non-semisimple-tqft, §2.2, equation (1) (auxiliary; the printed notion is `d`).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-3. -/
theorem qBracket_eq_zero_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    qBracket r x = 0 ↔ ∃ k : ℤ, x = k * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [qBracket, sub_eq_zero, qPow, qPow]
  have hna : (Real.pi : ℂ) * I * -x / r = -(Real.pi * I * x / r) := by ring
  rw [hna]
  constructor
  · intro h
    have h1 : exp (2 * (Real.pi * I * x / r)) = 1 := by
      rw [two_mul, exp_add]
      nth_rewrite 2 [h]
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hre : (2 * (Real.pi * I * x / r)).re = 0 := by
      have := congrArg norm h1
      rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
      exact this
    have hcos : Real.cos (2 * (Real.pi * I * x / r)).im = 1 := by
      have := congrArg Complex.re h1
      rw [Complex.exp_re, hre, Real.exp_zero, one_mul, one_re] at this
      exact this
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
    have h2a : 2 * (Real.pi * I * x / r) = (n : ℂ) * (2 * Real.pi) * I := by
      apply Complex.ext
      · rw [hre]
        simp only [mul_re, intCast_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
          sub_zero, intCast_im, mul_im, zero_mul, add_zero, I_re, I_im, mul_one, sub_self]
      · rw [← hn]
        simp only [mul_im, mul_re, intCast_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
          mul_zero, sub_zero, intCast_im, zero_mul, add_zero, I_im, mul_one, I_re]
    have hA : 2 * (Real.pi * I * x / r) * r = 2 * Real.pi * I * x := by
      field_simp
    refine ⟨n, ?_⟩
    have h3 : (2 * Real.pi * I : ℂ) * (x - n * r) = 0 := by
      linear_combination (r : ℂ) * h2a - hA
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hpi
    · exact sub_eq_zero.mp h
  · rintro ⟨k, rfl⟩
    have e : (Real.pi : ℂ) * I * (k * r) / r = k * (Real.pi * I) := by
      field_simp
    rw [e, ← neg_mul, ← Int.cast_neg, exp_int_mul, exp_int_mul, exp_pi_mul_I, zpow_neg,
      ← inv_zpow, inv_neg, inv_one]

/-- `{m} ≠ 0` for `0 < m < r`.
See more: bcgp-non-semisimple-tqft, §2.2, equation (1) (auxiliary; the printed notion is `d`).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-3. -/
theorem qBracket_natCast_ne_zero {r m : ℕ} (h0 : 0 < m) (hm : m < r) :
    qBracket r (m : ℂ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (qBracket_eq_zero_iff (by omega) _).mp h
  have hz : ((m : ℤ) : ℂ) = ((k * r : ℤ) : ℂ) := by push_cast; exact hk
  have hd : (r : ℤ) ∣ (m : ℤ) := ⟨k, by rw [Int.cast_injective hz]; ring⟩
  have := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hd) hm
  omega

/-- `q^{kr + y} = (−1)^k q^y` (`r ≠ 0`, `k ∈ ℤ`).
See more: bcgp-non-semisimple-tqft, §2.2, equation (1) (auxiliary; the printed notion is `d`).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-4. -/
theorem qPow_intCast_mul_add {r : ℕ} (hr : r ≠ 0) (k : ℤ) (y : ℂ) :
    qPow r (k * r + y) = (-1) ^ k * qPow r y := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have e : (Real.pi : ℂ) * I * (k * r + y) / r = k * (Real.pi * I) + Real.pi * I * y / r := by
    field_simp
  rw [qPow, qPow, e, exp_add, exp_int_mul, exp_pi_mul_I]

/-- The normalisation `QuantumSl2.normalization` does not vanish on the typical colours:
`d(β) ≠ 0` for `β ∈ C̈ = (ℂ ∖ ℤ) ∪ rℤ`, `r ≥ 2` (each factor `{j}/{β + r − j}`, `0 < j < r`,
has non-zero numerator and denominator).
See more: bcgp-non-semisimple-tqft, §2.2, equation (1).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-3. -/
theorem normalization_ne_zero (r : ℕ) [r.AtLeastTwo] {β : ℂ} (hβ : β ∈ typicalColours r) :
    normalization r β ≠ 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  rw [normalization]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  refine div_ne_zero (qBracket_natCast_ne_zero (by omega) (by omega)) fun h => ?_
  obtain ⟨k, hk⟩ := (qBracket_eq_zero_iff hr _).mp h
  rcases hβ with hβ | ⟨m, rfl⟩
  · exact hβ ⟨k * r - r + j, by push_cast; linear_combination -hk⟩
  · have hz : ((j : ℤ) : ℂ) = (((m + 1 - k) * r : ℤ) : ℂ) := by
      push_cast; linear_combination -hk
    have hd : (r : ℤ) ∣ (j : ℤ) := ⟨m + 1 - k, by rw [Int.cast_injective hz]; ring⟩
    have := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hd) (by omega)
    omega

/-- The value of `QuantumSl2.normalization` on `rℤ`: `d(kr) = (−1)^{(k+1)(r−1)}` for `k ∈ ℤ`,
`r ≥ 2` (each factor `{j}/{(k+1)r − j}` is `(−1)^k`).
See more: bcgp-non-semisimple-tqft, §2.2, equation (1).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-4. -/
theorem normalization_intCast_mul (r : ℕ) [r.AtLeastTwo] (k : ℤ) :
    normalization r (k * r) = (-1) ^ ((k + 1) * ((r - 1 : ℕ) : ℤ)) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hneg : ∀ n : ℤ, (-1 : ℂ) ^ (-n) = (-1) ^ n := fun n => by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsq : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hfac : ∀ j ∈ Finset.Icc 1 (r - 1),
      qBracket r j / qBracket r (k * r + r - j) = (-1) ^ k := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hD := qBracket_natCast_ne_zero (r := r) (m := j) (by omega) (by omega)
    have e1 : (k : ℂ) * r + r - j = ((k + 1 : ℤ) : ℂ) * r + -(j : ℂ) := by push_cast; ring
    have e2 : -((k : ℂ) * r + r - j) = ((-(k + 1) : ℤ) : ℂ) * r + (j : ℂ) := by push_cast; ring
    have hB : qBracket r (k * r + r - j) = (-1) ^ (k + 1) * (qPow r (-(j : ℂ)) - qPow r j) := by
      rw [qBracket, e2, e1, qPow_intCast_mul_add hr, qPow_intCast_mul_add hr, hneg]
      ring
    have hB' : qBracket r (k * r + r - j) = -((-1) ^ (k + 1)) * qBracket r j := by
      rw [hB, qBracket]; ring
    rw [hB', div_eq_iff (by
      refine mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))) hD)]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    linear_combination (-(qBracket r j)) * hsq
  rw [normalization, Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, zpow_mul, zpow_natCast, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_one, mul_pow]
  ring

/-- For a primitive `r`-th root of unity `ω`, `∏_{i=1}^{r−1} (y − ω^i) = ∑_{i<r} y^i`.
See more: bcgp-non-semisimple-tqft, §2.2, equation (1) (auxiliary; the printed notion is `d`).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-5. -/
theorem prod_sub_pow_succ {r : ℕ} (hr : 0 < r) {ω : ℂ} (hω : IsPrimitiveRoot ω r) (y : ℂ) :
    ∏ i ∈ range (r - 1), (y - ω ^ (i + 1)) = ∑ i ∈ range r, y ^ i := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have := X_pow_sub_C_eq_prod hω hr (one_pow (n + 1))
  rw [C_1, ← mul_geom_sum, prod_range_succ', pow_zero, mul_one, mul_comm, eq_comm] at this
  replace this := mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero 1) this
  apply_fun Polynomial.eval y at this
  simpa only [mul_one, map_pow, eval_prod, eval_sub, eval_X, eval_pow, eval_C, eval_geom_sum,
    Nat.add_sub_cancel] using this

/-- The printed closed form of `QuantumSl2.normalization` off the integers:
`d(β) = (−1)^{r−1} r {β}/{rβ}` for `β ∉ ℤ`, `r ≥ 2` (with `u = q^β` and `ω = q²` each factor
`{j}/{β + r − j}` is `u (ω^j − 1)/(ω^j − u²)`, and `∏_{j=1}^{r−1} (y − ω^j) = ∑_{i<r} y^i`).
See more: bcgp-non-semisimple-tqft, §2.2, equation (1).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz-sanity-5. -/
theorem normalization_eq_qBracket_div (r : ℕ) [r.AtLeastTwo] {β : ℂ}
    (hβ : β ∉ Set.range ((↑) : ℤ → ℂ)) :
    normalization r β = (-1) ^ (r - 1) * (r * qBracket r β / qBracket r (r * β)) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set s := qPow (n + 1) 1 with hs
  set u := qPow (n + 1) β with hu
  have hs0 : s ≠ 0 := exp_ne_zero _
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hadd : ∀ x y : ℂ, qPow (n + 1) (x + y) = qPow (n + 1) x * qPow (n + 1) y := fun x y => by
    simp only [qPow]; rw [← exp_add]; congr 1; ring
  have hneg : ∀ x : ℂ, qPow (n + 1) (-x) = (qPow (n + 1) x)⁻¹ := fun x => by
    simp only [qPow]; rw [← exp_neg]; congr 1; ring
  have hnat : ∀ m : ℕ, qPow (n + 1) m = s ^ m := fun m => by
    simp only [hs, qPow]; rw [← exp_nat_mul]; congr 1; ring
  have hrr : qPow (n + 1) ((n + 1 : ℕ) : ℂ) = -1 := by
    rw [qPow, ← exp_pi_mul_I]; congr 1; field_simp
  have hrβ : qPow (n + 1) ((n + 1 : ℕ) * β) = u ^ (n + 1) := by
    simp only [hu, qPow]; rw [← exp_nat_mul]; congr 1; field_simp
  have hω : IsPrimitiveRoot (s ^ 2) (n + 1) := by
    have e : s ^ 2 = exp (2 * Real.pi * I / ((n + 1 : ℕ) : ℂ)) := by
      simp only [hs, qPow]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact Complex.isPrimitiveRoot_exp (n + 1) hr
  have hU : (u ^ 2) ^ (n + 1) ≠ 1 := by
    intro h
    have e : (u ^ 2) ^ (n + 1) = exp (β * (2 * Real.pi * I)) := by
      simp only [hu, qPow]; rw [← pow_mul, ← exp_nat_mul]; congr 1; field_simp; push_cast; ring
    rw [e, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact hβ ⟨m, (mul_right_cancel₀ hpi hm).symm⟩
  set S := ∑ i ∈ range (n + 1), (u ^ 2) ^ i with hS
  have hgeom : S * (u ^ 2 - 1) = (u ^ 2) ^ (n + 1) - 1 := geom_sum_mul _ _
  have hS0 : S ≠ 0 := by
    intro h; rw [h, zero_mul, eq_comm, sub_eq_zero] at hgeom; exact hU hgeom
  have hfac : ∀ j ∈ Icc 1 (n + 1 - 1),
      qBracket (n + 1) j / qBracket (n + 1) (β + (n + 1 : ℕ) - j) =
        u * ((s ^ 2) ^ j - 1) / ((s ^ 2) ^ j - u ^ 2) := by
    intro j _
    have e1 : qBracket (n + 1) j = ((s ^ 2) ^ j - 1) / s ^ j := by
      rw [qBracket, hneg, hnat]; field_simp; ring
    have ea : qPow (n + 1) (β + (n + 1 : ℕ) - j) = -(u / s ^ j) := by
      rw [sub_eq_add_neg, hadd, hadd, hneg, hrr, hnat, ← hu]; ring
    have e2 : qBracket (n + 1) (β + (n + 1 : ℕ) - j) = ((s ^ 2) ^ j - u ^ 2) / (s ^ j * u) := by
      rw [qBracket, hneg, ea]
      field_simp; ring
    rw [e1, e2, div_div_eq_mul_div]
    congr 1; field_simp
  have hIcc : ∀ f : ℕ → ℂ, ∏ j ∈ Icc 1 (n + 1 - 1), f j = ∏ i ∈ range n, f (i + 1) := by
    intro f
    rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
      Nat.add_sub_cancel]
    exact prod_congr rfl fun i _ => by rw [add_comm]
  have hnum := hω.prod_pow_sub_one_eq_order
  have hden := prod_sub_pow_succ (by omega : 0 < n + 1) hω (u ^ 2)
  rw [Nat.add_sub_cancel] at hden
  have hneg1 : ∀ i ∈ range n, (s ^ 2) ^ (i + 1) - u ^ 2 = (-1) * (u ^ 2 - (s ^ 2) ^ (i + 1)) :=
    fun _ _ => by ring
  rw [normalization, prod_congr rfl hfac, hIcc, prod_div_distrib, prod_mul_distrib, prod_const,
    card_range, prod_congr rfl hneg1, prod_mul_distrib, prod_const, card_range, hden,
    Nat.add_sub_cancel]
  rw [qBracket, qBracket, hneg, hneg, hrβ, ← hu]
  have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hD : u ^ (n + 1) - (u ^ (n + 1))⁻¹ ≠ 0 := by
    intro h
    apply hU
    rw [sub_eq_zero] at h
    have h2 : u ^ (n + 1) * u ^ (n + 1) = 1 := by
      nth_rewrite 2 [h]; exact mul_inv_cancel₀ (pow_ne_zero _ hu0)
    rw [← pow_mul, mul_comm 2, pow_mul, sq]; exact h2
  have hP : ∏ i ∈ range n, ((s ^ 2) ^ (i + 1) - 1) = (-1) ^ n * ((n : ℂ) + 1) := by
    linear_combination (-1) ^ n * hnum - (∏ i ∈ range n, ((s ^ 2) ^ (i + 1) - 1)) * hsq
  rw [hP]
  have key : u ^ n * (u ^ (n + 1) - (u ^ (n + 1))⁻¹) = (u - u⁻¹) * S := by
    field_simp
    linear_combination (-u ^ (n + 1)) * hgeom
  have hm : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  congr 1
  rw [show u ^ n * ((-1) ^ n * ((n : ℂ) + 1)) = (-1) ^ n * (u ^ n * ((n : ℂ) + 1)) by ring,
    mul_div_mul_left _ _ hm, div_eq_div_iff hS0 hD]
  push_cast
  linear_combination ((n : ℂ) + 1) * key

end QuantumSl2.FurtherChecks
