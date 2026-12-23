/-
The double sum of the surgeries on the figure-eight knot in the variables of the saddle.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.SineProduct
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Value

/-!
# The double sum in the variables of the saddle

With `a = r - 1 - (N + k)` and `b = N - k - 1` the product of consecutive sines in Habiro's formula
becomes a quotient of `r` by two products of initial sines.  The terms with `b - a` even cancel in
pairs, so the invariant is a multiple of the sum over all `a + b ≤ r - 2`.

## Main results

* `WRT.FigureEightAsymptotics.valueSum_eq_latticeSum`: the double sum in the new variables.
* `WRT.FigureEightAsymptotics.latticeSum_neg`: changing the sign of the slope.
* `WRT.FigureEightAsymptotics.surgeryValue_eq`: the value of the invariant in the new variables.
* `WRT.FigureEightAsymptotics.conj_surgeryValue_div_eq`: the normalised invariant.
-/

noncomputable section

open Finset Complex
open scoped Real ComplexConjugate

namespace WRT.FigureEightAsymptotics

/-- Habiro's term of colour `N` and index `k` by two products of initial sines. -/
theorem neg_four_pow_mul_prod_sin_eq {m N k : ℕ} (hk : k < N) (hNk : N + k < 2 * m + 1) :
    (-4 : ℝ) ^ k * ∏ i ∈ Icc (N - k) (N + k), Real.sin (2 * π * i / (2 * m + 1 : ℕ)) =
      (-1) ^ (N + m) * ((2 * m + 1 : ℕ) / 2) / (sineProduct (2 * m + 1) (2 * m + 1 - 1 - (N + k)) *
        sineProduct (2 * m + 1) (N - k - 1)) := by
  set a := 2 * m + 1 - 1 - (N + k) with ha
  have h := sineProduct_mul_sineProduct_mul_prod (m := m) (a := a) (b := N - k - 1) (by omega)
  have hset : Icc (N - k) (N + k) = Ico (N - k - 1 + 1) (2 * m + 1 - a) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [prod_mul_distrib, prod_const, ← hset, Nat.card_Icc,
    show N + k + 1 - (N - k) = 2 * k + 1 by omega, pow_succ, pow_mul] at h
  have hne : sineProduct (2 * m + 1) a * sineProduct (2 * m + 1) (N - k - 1) ≠ 0 :=
    left_ne_zero_of_mul (h.trans_ne (by positivity))
  have hsign : (-1 : ℝ) ^ (N + m) = (-1) ^ k * ((-1) ^ a * (-1) ^ m) := by
    rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
      neg_one_pow_eq_pow_mod_two (n := k + (a + m)),
      show (N + m) % 2 = (k + (a + m)) % 2 by omega]
  rw [eq_div_iff hne, hsign, show (-4 : ℝ) ^ k = (-1) ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
  push_cast at h ⊢
  linear_combination (-1 : ℝ) ^ k / 2 * h

/-- The summand of colour `N` and index `k` is a multiple of the term in the new variables. -/
theorem summand_eq (p : ℤ) {m N k : ℕ} (hk : k < N) (hNk : N + k < 2 * m + 1) :
    (Real.sin (2 * π * N / (2 * m + 1 : ℕ)) : ℂ) *
        (-cexp (π * I / (2 * m + 1 : ℕ))) ^ (p * ((N : ℤ) ^ 2 - 1)) *
        (((-4 : ℝ) ^ k *
          ∏ i ∈ Icc (N - k) (N + k), Real.sin (2 * π * i / (2 * m + 1 : ℕ)) : ℝ) : ℂ) =
      -(I * (2 * m + 1 : ℕ) / 2) *
        cexp (π * I * p * (3 * (2 * m + 1 : ℕ) / 4 - 1 / (2 * m + 1 : ℕ))) *
        latticeTerm p (2 * m + 1) (2 * m + 1 - 1 - (N + k)) (N - k - 1) := by
  set r := 2 * m + 1 with hr
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd : (((N - k - 1 : ℕ) : ℤ) : ℤ) - ((r - 1 - (N + k) : ℕ) : ℤ) = 2 * N - r := by omega
  have hdR : ((N - k - 1 : ℕ) : ℝ) - ((r - 1 - (N + k) : ℕ) : ℝ) = 2 * N - r := by
    exact_mod_cast hd
  have hdC : ((N - k - 1 : ℕ) : ℂ) - ((r - 1 - (N + k) : ℕ) : ℂ) = 2 * N - r := by
    exact_mod_cast hd
  have hsin : Real.sin (π * (2 * N - r) / r) = -Real.sin (2 * π * N / r) := by
    rw [← Real.sin_sub_pi]
    congr 1
    field_simp
  have hhalf : cexp (π * I * (2 * N - r) / 2) = -I * (-1) ^ (N + m) := by
    rw [show (π : ℂ) * I * (2 * N - r) / 2 =
      ((N + m : ℕ) : ℂ) * (π * I) + (-(π / 2 * I) + ((-m : ℤ) : ℂ) * (2 * π * I)) by
      rw [hr]; push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  have hphase : (-cexp (π * I / r)) ^ (p * ((N : ℤ) ^ 2 - 1)) =
      cexp (π * I * p * (3 * r / 4 - 1 / r)) * cexp (π * I * p * (2 * N - r) ^ 2 / (4 * r)) := by
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self (N : ℤ)
    have hj' : (N : ℂ) * (N + 1) = j + j := by exact_mod_cast hj
    rw [← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add, ← Complex.exp_int_mul,
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨p * (j - m - 1), ?_⟩
    have hm : 2 * (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (2 * m + 1 : ℕ) ≠ 0 by omega)
    rw [hr]
    push_cast
    field_simp
    linear_combination 4 * (p : ℂ) * (2 * m + 1) * hj'
  rw [neg_four_pow_mul_prod_sin_eq hk hNk, latticeTerm, hdR, hdC, hsin, hhalf, hphase]
  simp only [← hr]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The terms of the lattice sum with `b - a` even cancel in pairs. -/
theorem latticeSum_eq_sum_odd (p : ℤ) (r : ℕ) :
    latticeSum p r =
      ∑ x ∈ ((range (r - 1)).sigma fun a => range (r - 1 - a)).filter (fun x => Odd (x.1 + x.2)),
        latticeTerm p r x.1 x.2 := by
  rw [latticeSum, Finset.sum_sigma', ← sum_filter_add_sum_filter_not _
    (fun x : Σ _ : ℕ, ℕ => Odd (x.1 + x.2)), add_eq_left]
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx h0 hswap => h0 ?_)
    (fun x hx => ?_) fun x _ => rfl
  · obtain ⟨-, hx⟩ := mem_filter.1 hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (x.2 : ℤ) - x.1 = 2 * n :=
      ⟨((x.2 : ℤ) - x.1) / 2, by rw [Nat.odd_iff] at hx; omega⟩
    have hn' : (x.2 : ℂ) - x.1 = 2 * n := by exact_mod_cast hn
    have hn'' : (x.1 : ℂ) - x.2 = -(2 * n) := by linear_combination -hn'
    have e : cexp (π * I * (-(2 * (n : ℂ))) / 2) = cexp (π * I * (2 * (n : ℂ)) / 2) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩
    have hs : (π * ((x.1 : ℝ) - x.2) / r) = -(π * ((x.2 : ℝ) - x.1) / r) := by ring
    rw [latticeTerm, latticeTerm, hs, Real.sin_neg, hn', hn'', e, neg_sq,
      mul_comm (sineProduct r x.2)]
    push_cast
    ring
  · obtain ⟨a, b⟩ := x
    obtain rfl : b = a := (Sigma.mk.inj hswap).1
    simp [latticeTerm]
  · obtain ⟨a, b⟩ := x
    simp only [mem_filter, mem_sigma, mem_range, Nat.odd_iff] at hx ⊢
    omega

/-- The double sum in the variables of the saddle. -/
theorem valueSum_eq_latticeSum (p : ℤ) {r : ℕ} (hr : Odd r) :
    valueSum p r =
      -(I * r / 2) * cexp (π * I * p * (3 * r / 4 - 1 / r)) * latticeSum p r := by
  obtain ⟨m, rfl⟩ := hr
  set r := 2 * m + 1 with hr
  simp only [valueSum, Complex.ofReal_sum, mul_sum]
  rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.1 + x.2 < r)]
  · rw [latticeSum_eq_sum_odd, mul_sum]
    refine sum_nbij' (fun x => ⟨r - 1 - (x.1 + x.2), x.1 - x.2 - 1⟩)
      (fun x => ⟨(r + x.2 - x.1) / 2, (r - 2 - x.1 - x.2) / 2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨N, k⟩ h
      simp only [mem_filter, mem_sigma, mem_range, Nat.odd_iff] at h ⊢
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_sigma, mem_range, Nat.odd_iff] at h ⊢
      omega
    · rintro ⟨N, k⟩ h
      simp only [mem_filter, mem_sigma, mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_sigma, mem_range, Nat.odd_iff] at h
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
    · rintro ⟨N, k⟩ h
      simp only [mem_filter, mem_sigma, mem_range] at h
      exact summand_eq p h.1.2 h.2
  · rintro ⟨N, k⟩ h h0
    simp only [mem_sigma, mem_range] at h
    by_contra hNk
    simp only at hNk
    refine h0 ?_
    rw [prod_eq_zero (i := r) (by simp only [mem_Icc]; omega)]
    · simp
    · have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [mul_div_cancel_right₀ _ hr0, Real.sin_two_pi]

/-- Changing the sign of the slope conjugates the lattice sum up to sign. -/
theorem latticeSum_neg (p : ℤ) (r : ℕ) : latticeSum (-p) r = -conj (latticeSum p r) := by
  rw [latticeSum_eq_sum_odd, latticeSum_eq_sum_odd, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (x.2 : ℤ) - x.1 = 2 * n + 1 :=
    ⟨((x.2 : ℤ) - x.1) / 2, by have := Nat.odd_iff.1 (mem_filter.1 hx).2; omega⟩
  have hn' : (x.2 : ℂ) - x.1 = 2 * n + 1 := by exact_mod_cast hn
  have e : cexp (-(π * I * (2 * (n : ℂ) + 1) / 2)) = -cexp (π * I * (2 * (n : ℂ) + 1) / 2) := by
    rw [← neg_one_mul (cexp _), ← Complex.exp_pi_mul_I, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n - 1, by push_cast; ring⟩
  simp only [latticeTerm, map_div₀, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, map_sub, map_natCast, map_intCast, map_ofNat, map_pow]
  rw [hn']
  rw [show (π : ℂ) * -I * (2 * n + 1) / 2 = -(π * I * (2 * (n : ℂ) + 1) / 2) by ring, e]
  push_cast
  ring_nf

/-- The value of the invariant in the variables of the saddle. -/
theorem surgeryValue_eq (p : ℤ) {r : ℕ} (hr : Odd r) :
    surgeryValue p r = -I * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I) *
      cexp (π * I * p * (3 * r / 4 - 1 / r)) * latticeSum p r := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact Nat.not_odd_zero hr)
  rw [surgeryValue, valueSum_eq_latticeSum p hr]
  field_simp

/-- The invariant divided by its value on the 3-sphere, conjugated, as in the statement. -/
theorem conj_surgeryValue_div_eq (p : ℤ) {r : ℕ} (hr : Odd r) :
    conj (surgeryValue p r) / ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) =
      I * cexp (π * I * ((Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) - p * (3 * r / 4 - 1 / r))) *
        ((Real.sqrt r / (2 * Real.sin (2 * π / r)) : ℝ) : ℂ) * conj (latticeSum p r) := by
  simp only [surgeryValue_eq p hr, map_mul, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, map_sub, map_natCast, map_intCast, map_ofNat, map_neg, map_add, map_one]
  rw [show (π : ℂ) * I * ((Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) - p * (3 * r / 4 - 1 / r)) =
      -(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * -I + π * -I * p * (3 * r / 4 - 1 / r) by
    ring, Complex.exp_add, ← inv_div (2 * Real.sin (2 * π / r))]
  push_cast
  ring

end WRT.FigureEightAsymptotics

end
