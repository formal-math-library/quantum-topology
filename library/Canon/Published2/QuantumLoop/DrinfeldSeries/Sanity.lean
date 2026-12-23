import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Published2.QuantumLoop.DrinfeldSeries

/-!
# Tests for the Drinfeld series

The series has constant term `1` and solves its equation, and it is the only one that does.  The
coefficients that the equation does not determine are zero.  On a module over a quantum affine
algebra with the Drinfeld tuple `P` it takes the eigenvalues of `φ^+_{i,r}` to the polynomial `P_i`.
-/

namespace Published2.QuantumLoop.DrinfeldSeriesSanity

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine

variable {K : Type*} [Field K] {b : K} {Φ : PowerSeries K}

/-- The constant term is `1`. -/
theorem constantCoeff_drinfeldSeries : constantCoeff (drinfeldSeries b Φ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, drinfeldSeries, coeff_mk, drinfeldCoeff]

theorem mul_eq_iff (P : PowerSeries K) :
    Φ * P = C (constantCoeff Φ) * rescale b P ↔
      ∀ n, ∑ k : Fin n, coeff (n - k) Φ * coeff k P =
        constantCoeff Φ * (b ^ n - 1) * coeff n P := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun n => ?_
  rw [mul_comm Φ, coeff_mul, coeff_C_mul, coeff_rescale,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i P * coeff j Φ,
    Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    ← Fin.sum_univ_eq_sum_range fun k => coeff k P * coeff (n - k) Φ]
  simp only [mul_comm (coeff _ P) (coeff _ Φ)]
  constructor <;> intro h <;> linear_combination h

/-- The Drinfeld series solves its equation. -/
theorem mul_drinfeldSeries (hΦ : constantCoeff Φ ≠ 0) (hb : ∀ n ≠ 0, b ^ n ≠ 1) :
    Φ * drinfeldSeries b Φ = C (constantCoeff Φ) * rescale b (drinfeldSeries b Φ) := by
  refine (mul_eq_iff _).2 fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [drinfeldSeries, coeff_mk]
    rw [drinfeldCoeff, mul_div_cancel₀]
    exact mul_ne_zero hΦ (sub_ne_zero.2 (hb _ n.succ_ne_zero))

/-- The Drinfeld series is the only solution with constant term `1`. -/
theorem eq_drinfeldSeries (hΦ : constantCoeff Φ ≠ 0) (hb : ∀ n ≠ 0, b ^ n ≠ 1) {P : PowerSeries K}
    (hP : constantCoeff P = 1) (h : Φ * P = C (constantCoeff Φ) * rescale b P) :
    P = drinfeldSeries b Φ := by
  have h1 := (mul_eq_iff P).1 h
  have h2 := (mul_eq_iff _).1 (mul_drinfeldSeries hΦ hb)
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, hP, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_drinfeldSeries]
    · refine mul_left_cancel₀ (mul_ne_zero hΦ (sub_ne_zero.2 (hb n hn))) ?_
      exact (h1 n).symm.trans ((Finset.sum_congr rfl fun k _ => by rw [ih k k.2]).trans (h2 n))

/-- The coefficients that the equation does not determine are zero. -/
theorem coeff_drinfeldSeries_eq_zero {n : ℕ} (hn : n ≠ 0) (h : constantCoeff Φ = 0 ∨ b ^ n = 1) :
    coeff n (drinfeldSeries b Φ) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : constantCoeff Φ * (b ^ (n + 1) - 1) = 0 := mul_eq_zero.2 (h.imp_right sub_eq_zero.2)
  rw [drinfeldSeries, coeff_mk, drinfeldCoeff, h1, div_zero]

/-- On a module with the Drinfeld tuple `P`, the eigenvalues of the operators `φ^+_{i,r}` on a
highest ℓ-weight vector give the polynomial `P i`. -/
theorem drinfeldSeries_eigenvalues {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hq : ∀ n ≠ 0, q ^ n ≠ 1) {P : I → Polynomial ℂ}
    (hP : IsDrinfeldTuple P) {v : V}
    (hv : IsHighestLWeightVector C q V (fun i => frPolynomial C q i (P i)) v)
    {Φ : ℤˣ → I → ℤ → ℂ} (hΦ : IsHighestLWeightVectorOf C q V Φ v) (i : I) :
    drinfeldSeries ((qPow C q i : ℂ) ^ 2)⁻¹ (PowerSeries.mk fun n => Φ 1 i n) = P i := by
  obtain ⟨-, Ψ, hΨ, h1, -⟩ := hv.2.2.2 i
  have h0 : (P i).coeff 0 ≠ 0 := by rw [hP i]; exact one_ne_zero
  have h2 := ((frPolynomial_series_iff (C := C) (q := q) i h0 (Ψ 1)).2.1).1 (by
    rw [hP i, inv_one, Polynomial.C_1, one_mul]
    exact h1)
  have e : (PowerSeries.mk fun n => Φ 1 i n) = Ψ 1 := by
    refine PowerSeries.ext fun n => ?_
    have h3 := (hΦ.2.2.2 1 i n).symm.trans ((by simpa using hΨ 1 n) :
      phi C q 1 i n • v = coeff n (Ψ 1) • v)
    rw [coeff_mk]
    exact smul_left_injective ℂ hv.1 h3
  have hc : constantCoeff (Ψ 1) = (qPow C q i : ℂ) ^ (P i).natDegree := by
    have h3 := congrArg (coeff 0) h2
    rw [coeff_C_mul, coeff_rescale] at h3
    simpa [hP i] using h3
  rw [e]
  refine (eq_drinfeldSeries (by rw [hc]; simp) (fun n hn h => ?_) (by simp [hP i]) ?_).symm
  · refine hq (C.d i * (2 * n)) (by have := C.d_pos i; positivity) (Units.ext ?_)
    rw [pow_mul, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    rw [inv_pow, inv_eq_one] at h
    exact h
  · rw [h2, hc]

end Published2.QuantumLoop.DrinfeldSeriesSanity
