/-
Tests for power sums and their plethysms.
-/
import Canon.SymmetricFunction.PowerSum
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Tests for power sums

* the first values and Newton's identity, which fixes all of them;
* in finitely many variables `p_k` is the sum of the `k`-th powers, Mathlib's `MvPolynomial.psum`,
  and the plethysm with `p_m` puts the `m`-th powers for the variables;
* the plethysm with `p₁` is the identity and nothing else, that with `p₂` exists and is given by
  the even coefficients of `H(t) H(-t)`, and the identity is not the latter.
-/

namespace SymmetricFunction.Sanity

open MvPolynomial Finset

/-- A complete function of positive degree is a variable. -/
theorem complete_succ (R : Type*) [CommRing R] (j : ℕ) :
    complete R ((j + 1 : ℕ) : ℤ) = X j := by
  rw [complete, if_neg (by omega), if_neg (by omega)]
  congr 1

/-- The complete function of degree zero. -/
theorem complete_zero (R : Type*) [CommRing R] : complete R ((0 : ℕ) : ℤ) = 1 := by simp [complete]

/-- Newton's identity `(k + 1) h_(k + 1) = ∑ p_(i + 1) h_(k - i)`, the sum over `i ≤ k`. -/
theorem powerSum_newton (R : Type*) [CommRing R] (k : ℕ) :
    ((k + 1 : ℕ) : MvPolynomial ℕ R) * X k =
      ∑ i ∈ range (k + 1), powerSum R (i + 1) * complete R ((k - i : ℕ) : ℤ) := by
  rw [sum_range_succ, Nat.sub_self, complete_zero, mul_one]
  have hc : complete R ((k : ℤ) + 1) = X k := by exact_mod_cast complete_succ R k
  conv_rhs => arg 2; rw [powerSum, hc]
  rw [← Fin.sum_univ_eq_sum_range]
  have h : ∀ i : Fin k, powerSum R ((i : ℕ) + 1) * complete R ((k - (i : ℕ) : ℕ) : ℤ) =
      powerSum R ((i : ℕ) + 1) * complete R ((k : ℤ) - (i : ℕ)) := fun i => by
    rw [Nat.cast_sub i.2.le]
  simp only [h, add_sub_cancel]

/-- The power sums of degree `0` to `3`. -/
theorem powerSum_values :
    powerSum ℤ 0 = 0 ∧ powerSum ℤ 1 = X 0 ∧ powerSum ℤ 2 = 2 * X 1 - X 0 * X 0 ∧
      powerSum ℤ 3 = 3 * X 2 - 3 * (X 0 * X 1) + X 0 ^ 3 := by
  have h1 : powerSum ℤ 1 = X 0 := by
    simpa [Finset.sum_range_succ, complete] using (powerSum_newton ℤ 0).symm
  have h2 : powerSum ℤ 2 = 2 * X 1 - X 0 * X 0 := by
    have := powerSum_newton ℤ 1
    simp [Finset.sum_range_succ, complete, h1] at this
    linear_combination -this
  refine ⟨by simp [powerSum], h1, h2, ?_⟩
  have := powerSum_newton ℤ 2
  simp [Finset.sum_range_succ, complete, h1, h2] at this
  linear_combination -this

/-- In finitely many variables, with the complete functions of these for the generators, the
power sum of degree `k + 1` is the sum of the powers. -/
theorem map_powerSum {R C : Type*} [CommRing R] [CommRing C] {N : ℕ} (x : Fin N → C)
    (φ : MvPolynomial ℕ R →+* C) (hφ : ∀ j, φ (X j) = JacobiTrudi.completeHom x (j + 1))
    (k : ℕ) : φ (powerSum R (k + 1)) = ∑ a, x a ^ (k + 1) := by
  refine JacobiTrudi.eq_sum_pow_of_newton (p := fun j => φ (powerSum R j)) x (fun j => ?_) k
  have hc : ∀ j : ℕ, φ (complete R j) = JacobiTrudi.completeHom x j := fun j => by
    cases j with
    | zero => rw [complete_zero, map_one, JacobiTrudi.completeHom_zero]
    | succ j => rw [complete_succ, hφ]
  have h := congrArg φ (powerSum_newton R j)
  rw [map_mul, map_natCast, hφ, map_sum] at h
  exact h.trans (sum_congr rfl fun i _ => by rw [map_mul, hc])

/-- An endomorphism is fixed by its values on the power sums. -/
theorem isPowerSumPlethysm_unique {m : ℕ} {ψ ψ' : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm m ψ) (h' : IsPowerSumPlethysm m ψ') : ψ = ψ' := by
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun j => ?_
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hc : ∀ i, i ≤ j → ψ (complete ℤ i) = ψ' (complete ℤ i) := fun i hi => by
      cases i with
      | zero => simp [complete]
      | succ i => rw [complete_succ, ih i (by omega)]
    have e := congrArg ψ (powerSum_newton ℤ j)
    have e' := congrArg ψ' (powerSum_newton ℤ j)
    simp only [map_mul, map_natCast, map_sum, h _ (Nat.succ_pos _),
      h' _ (Nat.succ_pos _)] at e e'
    rw [sum_congr rfl fun i _ => by rw [hc (j - i) (Nat.sub_le _ _)]] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero) (e.trans e'.symm)

/-- The plethysm with `p₁` is the identity. -/
theorem isPowerSumPlethysm_id : IsPowerSumPlethysm 1 (RingHom.id _) := fun k _ => by simp

/-- Only the identity is the plethysm with `p₁`. -/
theorem isPowerSumPlethysm_one_eq {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm 1 ψ) : ψ = RingHom.id _ :=
  isPowerSumPlethysm_unique h isPowerSumPlethysm_id

/-- The identity is not the plethysm with `p₂`. -/
theorem not_isPowerSumPlethysm_two_id :
    ¬ IsPowerSumPlethysm 2 (RingHom.id (MvPolynomial ℕ ℤ)) := by
  intro h
  have h1 := h 1 one_pos
  rw [RingHom.id_apply, mul_one, powerSum_values.2.1, powerSum_values.2.2.1] at h1
  have := congrArg (eval fun j => if j = 0 then (1 : ℤ) else 0) h1
  simp at this

/-- The plethysm with `p_m` sends `h₁` to `p_m`. -/
theorem isPowerSumPlethysm_apply {m : ℕ} {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm m ψ) : ψ (X 0) = powerSum ℤ m := by
  rw [← powerSum_values.2.1, h 1 one_pos, mul_one]

/-- A sum over `2 n` indices, by pairs. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ a ∈ range (2 * n), f a = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- The series `H(t) H(-t)` of the complete functions. -/
noncomputable def squareSeries : PowerSeries (MvPolynomial ℕ ℤ) :=
  (PowerSeries.mk fun n : ℕ => complete ℤ n) *
    PowerSeries.rescale (-1) (PowerSeries.mk fun n : ℕ => complete ℤ n)

/-- `H(t) H(-t)` has no odd coefficients. -/
theorem coeff_squareSeries_odd (k : ℕ) : PowerSeries.coeff (2 * k + 1) squareSeries = 0 := by
  have h : PowerSeries.rescale (-1 : MvPolynomial ℕ ℤ) squareSeries = squareSeries := by
    rw [squareSeries, map_mul, PowerSeries.rescale_rescale]
    simp [mul_comm, PowerSeries.rescale_one]
  have e := congrArg (PowerSeries.coeff (2 * k + 1)) h
  rw [PowerSeries.coeff_rescale, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    at e
  have h2 : (2 : MvPolynomial ℕ ℤ) * PowerSeries.coeff (2 * k + 1) squareSeries = 0 := by
    linear_combination -e
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Newton's identity for the series of the complete functions. -/
theorem derivative_completeSeries :
    PowerSeries.derivative (MvPolynomial ℕ ℤ) (PowerSeries.mk fun n : ℕ => complete ℤ n) =
      (PowerSeries.mk fun n : ℕ => complete ℤ n) *
        PowerSeries.mk fun i => powerSum ℤ (i + 1) := by
  ext1 k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, mul_comm (PowerSeries.mk _),
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, complete_succ, mul_comm]
  simpa using powerSum_newton ℤ k

/-- The logarithmic derivative of `H(t) H(-t)`. -/
theorem derivative_squareSeries :
    PowerSeries.derivative (MvPolynomial ℕ ℤ) squareSeries = squareSeries *
      ((PowerSeries.mk fun i => powerSum ℤ (i + 1)) -
        PowerSeries.rescale (-1) (PowerSeries.mk fun i => powerSum ℤ (i + 1))) := by
  have h : PowerSeries.derivative (MvPolynomial ℕ ℤ)
      (PowerSeries.rescale (-1) (PowerSeries.mk fun n : ℕ => complete ℤ n)) =
      -PowerSeries.rescale (-1) (PowerSeries.derivative (MvPolynomial ℕ ℤ)
        (PowerSeries.mk fun n : ℕ => complete ℤ n)) := by
    ext1 k
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg]
    ring
  rw [squareSeries, Derivation.leibniz, h, derivative_completeSeries, map_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The even coefficients of `H(t) H(-t)` obey Newton's identity with the even power sums. -/
theorem coeff_squareSeries_newton (k : ℕ) :
    ((k + 1 : ℕ) : MvPolynomial ℕ ℤ) * PowerSeries.coeff (2 * (k + 1)) squareSeries =
      ∑ i ∈ range (k + 1),
        powerSum ℤ (2 * (i + 1)) * PowerSeries.coeff (2 * (k - i)) squareSeries := by
  refine mul_left_cancel₀ (two_ne_zero' (MvPolynomial ℕ ℤ)) ?_
  have h := congrArg (PowerSeries.coeff (2 * k + 1)) derivative_squareSeries
  rw [PowerSeries.coeff_derivative, mul_comm squareSeries, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (2 * k + 1).succ = 2 * (k + 1) by omega,
    sum_range_two_mul, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
  rw [mul_sum]
  calc (2 : MvPolynomial ℕ ℤ) *
        (((k + 1 : ℕ) : MvPolynomial ℕ ℤ) * PowerSeries.coeff (2 * (k + 1)) squareSeries) =
      PowerSeries.coeff (2 * (k + 1)) squareSeries * (((2 * k + 1 : ℕ) : MvPolynomial ℕ ℤ) + 1) := by
        push_cast; ring
    _ = _ := h
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
      rw [show 2 * k + 1 - 2 * i = 2 * (k - i) + 1 by omega, coeff_squareSeries_odd,
        show 2 * k + 1 - (2 * i + 1) = 2 * (k - i) by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      ring

/-- The plethysm with `p₂` exists. -/
theorem exists_isPowerSumPlethysm_two :
    ∃ ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ, IsPowerSumPlethysm 2 ψ := by
  let ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
    eval₂Hom (Int.castRingHom _) fun j => PowerSeries.coeff (2 * (j + 1)) squareSeries
  have hX : ∀ j, ψ (X j) = PowerSeries.coeff (2 * (j + 1)) squareSeries := fun j =>
    eval₂Hom_X' _ _ j
  have hc : ∀ j : ℕ, ψ (complete ℤ j) = PowerSeries.coeff (2 * j) squareSeries := fun j => by
    cases j with
    | zero =>
      rw [complete_zero, map_one, Nat.mul_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        squareSeries, map_mul]
      simp [← PowerSeries.coeff_zero_eq_constantCoeff, complete]
    | succ j => rw [complete_succ, hX]
  have key : ∀ k, ψ (powerSum ℤ (k + 1)) = powerSum ℤ (2 * (k + 1)) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have e := congrArg ψ (powerSum_newton ℤ k)
      simp only [map_mul, map_natCast, map_sum, hX, hc, coeff_squareSeries_newton] at e
      rw [sum_range_succ, sum_range_succ,
        sum_congr rfl fun i (hi : i ∈ range k) => by rw [← ih i (mem_range.1 hi)],
        add_right_inj, Nat.sub_self, Nat.mul_zero] at e
      rw [show PowerSeries.coeff 0 squareSeries = (1 : MvPolynomial ℕ ℤ) by
        rw [← Nat.mul_zero 2, ← hc 0, complete_zero, map_one], mul_one, mul_one] at e
      exact e.symm
  refine ⟨ψ, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact key j

/-- In the polynomial ring in `N` variables `p_(k + 1)` becomes Mathlib's power sum. -/
theorem map_powerSum_eq_psum {R : Type*} [CommRing R] (N k : ℕ) :
    eval₂Hom C (fun j => JacobiTrudi.completeHom (X : Fin N → MvPolynomial (Fin N) R) (j + 1))
      (powerSum R (k + 1)) = psum (Fin N) R (k + 1) :=
  map_powerSum _ _ (fun j => eval₂Hom_X' _ _ j) k

/-- In finitely many variables the plethysm with `p_m` sends `h_k` to the complete function of
their `m`-th powers. -/
theorem map_isPowerSumPlethysm_complete {C : Type*} [CommRing C] [IsDomain C] [CharZero C]
    {N m : ℕ} (hm : 0 < m) (x : Fin N → C) (φ : MvPolynomial ℕ ℤ →+* C)
    (hφ : ∀ j, φ (X j) = JacobiTrudi.completeHom x (j + 1))
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (h : IsPowerSumPlethysm m ψ) (k : ℕ) :
    φ (ψ (complete ℤ k)) = JacobiTrudi.completeHom (fun a => x a ^ m) k :=
  JacobiTrudi.map_adams_eq_completeHom hm (powerSum ℤ)
    (fun j => by rw [complete_succ]; exact powerSum_newton ℤ j) ψ
    (fun j => h _ j.succ_pos) φ x hφ k

/-- The plethysms with `p_m` and `p_n` compose to that with `p_(m n)`. -/
theorem isPowerSumPlethysm_comp {m n : ℕ} (hn : 0 < n)
    {ψ ψ' : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (h : IsPowerSumPlethysm m ψ)
    (h' : IsPowerSumPlethysm n ψ') : IsPowerSumPlethysm (m * n) (ψ.comp ψ') := fun k hk => by
  rw [RingHom.comp_apply, h' k hk, h (n * k) (Nat.mul_pos hn hk), mul_assoc]

/-- The source's definition: in finitely many variables the plethysm with `p_m` substitutes their
`m`-th powers in every symmetric function `q`. -/
theorem map_isPowerSumPlethysm {C : Type*} [CommRing C] [IsDomain C] [CharZero C]
    {N m : ℕ} (hm : 0 < m) (x : Fin N → C) (φ φ' : MvPolynomial ℕ ℤ →+* C)
    (hφ : ∀ j, φ (X j) = JacobiTrudi.completeHom x (j + 1))
    (hφ' : ∀ j, φ' (X j) = JacobiTrudi.completeHom (fun a => x a ^ m) (j + 1))
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (h : IsPowerSumPlethysm m ψ)
    (q : MvPolynomial ℕ ℤ) : φ (ψ q) = φ' q := by
  have : φ.comp ψ = φ' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by
    rw [RingHom.comp_apply, hφ', ← complete_succ]
    exact map_isPowerSumPlethysm_complete hm x φ hφ h (j + 1)
  exact RingHom.congr_fun this q

/-- For every `m ≥ 1` there is exactly one plethysm with `p_m`. -/
theorem existsUnique_of_pos {m : ℕ} (hm : 0 < m) : ∃! ψ, IsPowerSumPlethysm m ψ :=
  existsUnique_isPowerSumPlethysm hm

end SymmetricFunction.Sanity
