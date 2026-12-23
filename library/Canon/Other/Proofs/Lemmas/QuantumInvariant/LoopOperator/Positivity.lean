import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.CupCapAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Positivity of the weighted trace form at a formal parameter

With real coefficients the bracket parameter is fixed by conjugation, so the cup-cap algebra holds
the conjugate transpose of each of its members. As the trace weights are all `-1` at `h = 0`, the
trace form is definite there: a member that pairs to zero to high order with all products of
squares of crossings vanishes to half that order, less a constant.
-/

noncomputable section

open Matrix PowerSeries Finset

namespace Canon.LoopOperator

/-- The formal parameter `-1 + h` of the bracket. -/
def seriesParameter : (ℂ⟦X⟧)ˣ :=
  (show IsUnit (-1 + PowerSeries.X : ℂ⟦X⟧) from isUnit_iff_constantCoeff.2 (by simp)).unit

/-- The value of the formal parameter. -/
theorem coe_seriesParameter : (seriesParameter : ℂ⟦X⟧) = -1 + PowerSeries.X := rfl

/-- Conjugation of the coefficients. -/
def conjSeries : ℂ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (starRingEnd ℂ)

/-- Conjugation fixes the formal parameter. -/
theorem conjSeries_seriesParameter :
    conjSeries (seriesParameter : ℂ⟦X⟧) = (seriesParameter : ℂ⟦X⟧) := by
  simp [conjSeries, coe_seriesParameter, PowerSeries.map_X]

/-- `A⁻⁴ - 1` is `h` times a unit at the formal parameter. -/
theorem exists_inv_pow_four_sub_one :
    ∃ v : (ℂ⟦X⟧)ˣ, (↑seriesParameter⁻¹ : ℂ⟦X⟧) ^ 4 - 1 = (PowerSeries.X : ℂ⟦X⟧) * v := by
  have hu : IsUnit ((↑seriesParameter⁻¹ : ℂ⟦X⟧) ^ 4 *
      ((2 - PowerSeries.X) * ((-1 + PowerSeries.X) ^ 2 + 1))) := by
    refine ((Units.isUnit _).pow 4).mul (isUnit_iff_constantCoeff.2 ?_)
    norm_num [map_mul, map_sub, map_add, map_pow, map_ofNat]
  refine ⟨hu.unit, ?_⟩
  have h := seriesParameter.inv_mul
  rw [IsUnit.unit_spec]
  simp only [coe_seriesParameter] at h ⊢
  generalize (↑seriesParameter⁻¹ : ℂ⟦X⟧) = B at h ⊢
  linear_combination (1 + B * (-1 + PowerSeries.X)) * (1 + B ^ 2 * (-1 + PowerSeries.X) ^ 2) * h

/-- The weight of a labelling is `(-1) ^ n` at `h = 0`. -/
theorem constantCoeff_positionWeight (n : ℕ) (s : Fin n → Bool) :
    constantCoeff (positionWeight seriesParameter n s) = (-1) ^ n := by
  have h0 : constantCoeff (↑seriesParameter⁻¹ : ℂ⟦X⟧) = -1 := by
    have h := congrArg constantCoeff seriesParameter.inv_mul
    rw [map_mul, coe_seriesParameter, map_add, map_neg, map_one, constantCoeff_X] at h
    linear_combination -h
  have h1 : ∀ a, constantCoeff (traceWeight seriesParameter a : ℂ⟦X⟧) = -1 := fun a => by
    cases a <;> simp [traceWeight, coe_seriesParameter, h0]
  simp [positionWeight, map_prod, h1]

/-- A weighted sum of squared norms that vanishes to order `M` makes the entries vanish to half
that order. -/
theorem coeff_eq_zero_of_sum_mul_conj {ι : Type*} [Fintype ι] (w : ι → ℂ⟦X⟧) {ε : ℂ} (hε : ε ≠ 0)
    (hw : ∀ i, constantCoeff (w i) = ε) (T : Matrix ι ι ℂ⟦X⟧) (M : ℕ)
    (h : PowerSeries.X ^ M ∣ ∑ s, w s * ∑ t, T s t * conjSeries (T s t)) :
    ∀ a, 2 * a < M → ∀ s t, coeff a (T s t) = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha
  have hterm : ∀ s t, coeff (2 * a) (w s * (T s t * conjSeries (T s t))) =
      ε * (Complex.normSq (coeff a (T s t)) : ℂ) := fun s t => by
    obtain ⟨Q, hQ⟩ : PowerSeries.X ^ a ∣ T s t :=
      X_pow_dvd_iff.2 fun b hb => ih b hb (by omega) s t
    have hc : coeff a (T s t) = constantCoeff Q := by
      rw [hQ, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
    have hσ : conjSeries (T s t) = PowerSeries.X ^ a * conjSeries Q := by
      simp [hQ, conjSeries, PowerSeries.map_X]
    rw [hc, hσ, hQ, show w s * (PowerSeries.X ^ a * Q * (PowerSeries.X ^ a * conjSeries Q)) =
      (w s * Q * conjSeries Q) * PowerSeries.X ^ (2 * a) by ring,
      coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul,
      map_mul, hw, Complex.normSq_eq_conj_mul_self, mul_assoc, mul_comm (constantCoeff Q)]
    rw [conjSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
  have h0 := X_pow_dvd_iff.1 h (2 * a) ha
  simp only [mul_sum, map_sum, hterm] at h0
  intro s t
  have hsum : ∑ s, ∑ t, Complex.normSq (coeff a (T s t)) = 0 := by
    have : ε * ((∑ s, ∑ t, Complex.normSq (coeff a (T s t)) : ℝ) : ℂ) = 0 := by
      simpa [mul_sum] using h0
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hε)
  have := (sum_eq_zero_iff_of_nonneg fun t _ => Complex.normSq_nonneg _).1
    ((sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun t _ => Complex.normSq_nonneg _).1 hsum s
      (mem_univ s)) t (mem_univ t)
  exact Complex.normSq_eq_zero.1 this

/-- A member of the cup-cap algebra whose weighted trace against every product of squares of
crossings vanishes to order `M` vanishes to order `(M - L) / 2`, for a constant `L`. -/
theorem exists_coeff_eq_zero (n : ℕ) : ∃ L : ℕ, ∀ T ∈ cupCapAlgebra seriesParameter n, ∀ M : ℕ,
    (∀ P ∈ Submonoid.closure (crossingSquares seriesParameter n),
      PowerSeries.X ^ M ∣ (diagonal (positionWeight seriesParameter n) * (T * P)).trace) →
      ∀ a, 2 * a + L < M → ∀ s t, coeff a (T s t) = 0 := by
  obtain ⟨v, hv⟩ := exists_inv_pow_four_sub_one
  obtain ⟨L, hL⟩ := exists_pow_smul_mem seriesParameter PowerSeries.X v hv n
  refine ⟨L, fun T hT M h a ha => ?_⟩
  have hY := hL _ (transpose_map_mem seriesParameter conjSeries conjSeries_seriesParameter n T hT)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hY
  have key : PowerSeries.X ^ M ∣ (diagonal (positionWeight seriesParameter n) *
      (T * ((PowerSeries.X : ℂ⟦X⟧) ^ L • (T.map conjSeries)ᵀ))).trace := by
    generalize (PowerSeries.X : ℂ⟦X⟧) ^ L • (T.map conjSeries)ᵀ = Y at hY ⊢
    induction hY using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using dvd_add hx hy
    | smul r x _ hx => simpa using dvd_mul_of_dvd_right hx r
  refine coeff_eq_zero_of_sum_mul_conj (positionWeight seriesParameter n)
    (pow_ne_zero n (neg_ne_zero.2 one_ne_zero))
    (constantCoeff_positionWeight n) T (M - L) ?_ a (by omega)
  rw [mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul,
    show M = L + (M - L) by omega, pow_add] at key
  have := (mul_dvd_mul_iff_left (pow_ne_zero L PowerSeries.X_ne_zero)).1 key
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, mul_sum] using this

end Canon.LoopOperator
