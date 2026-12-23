import Canon.Published2.LogRatio
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for additive log-ratio coordinates

* Values: the composition `(1, 2, 4, 8)` with the first and with the last part as reference; the
  coordinates zero belong to the barycentre; for two parts the transformation is the logit and its
  inverse is the logistic function.
* Only the proportions matter: a common factor does not change the coordinates.
* The two transformations are inverse to each other: they identify the points of the simplex with
  positive coordinates with the space `ℝⁿ`.
* Another reference part subtracts its coordinate.
-/

namespace LogRatioSanity

open Published2.LogRatio

variable {n : ℕ} (r : Fin (n + 1))

/-- The coordinates of the composition `(1, 2, 4, 8)` with the first part as reference. -/
theorem additive_first :
    additive 0 ![1, 2, 4, 8] = ![Real.log 2, Real.log 4, Real.log 8] := by
  funext i
  fin_cases i <;> simp [additive]

/-- The coordinates of the composition `(1, 2, 4, 8)` with the last part as reference. -/
theorem additive_last :
    additive (Fin.last 3) ![1, 2, 4, 8] = ![-Real.log 8, -Real.log 4, -Real.log 2] := by
  have h (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) (hc : a * c = b) :
      Real.log (a / b) = -Real.log c := by
    rw [← Real.log_inv, ← hc, div_mul_cancel_left₀ ha]
  have h1 := h 1 8 (by norm_num) (by norm_num) 8 (by norm_num)
  have h2 := h 2 8 (by norm_num) (by norm_num) 4 (by norm_num)
  have h3 := h 4 8 (by norm_num) (by norm_num) 2 (by norm_num)
  funext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- A common factor does not change the log-ratios. -/
theorem additive_smul (c : ℝ) (hc : 0 < c) (x : Fin (n + 1) → ℝ) :
    additive r (c • x) = additive r x := by
  funext i
  simp only [additive, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-- The coordinates zero are those of the barycentre. -/
theorem logistic_zero (j : Fin (n + 1)) : logistic r 0 j = 1 / (n + 1) := by
  have h : (r.insertNth (α := fun _ => ℝ) 0 (0 : Fin n → ℝ)) = 0 := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove r k with rfl | ⟨i, rfl⟩ <;> simp
  show Real.exp (r.insertNth (α := fun _ => ℝ) 0 0 j) / _ = _
  simp only [h]
  simp

/-- The coordinates of the point with given log-ratios are positive. -/
theorem logistic_pos (y : Fin n → ℝ) (j : Fin (n + 1)) : 0 < logistic r y j :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

/-- The point given by `y` has the log-ratios `y`. -/
theorem additive_logistic (y : Fin n → ℝ) : additive r (logistic r y) = y := by
  funext i
  have hs : ∑ k, Real.exp (r.insertNth (α := fun _ => ℝ) 0 y k) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  show Real.log ((Real.exp (r.insertNth (α := fun _ => ℝ) 0 y (r.succAbove i)) / _) /
    (Real.exp (r.insertNth (α := fun _ => ℝ) 0 y r) / _)) = _
  rw [div_div_div_cancel_right₀ hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
    Real.exp_zero, div_one, Real.log_exp]

/-- A positive vector is recovered from its log-ratios up to the factor that makes its sum one. -/
theorem logistic_additive (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 < x j) (j : Fin (n + 1)) :
    logistic r (additive r x) j = x j / ∑ k, x k := by
  have h (k : Fin (n + 1)) :
      Real.exp (r.insertNth (α := fun _ => ℝ) 0 (additive r x) k) = x k / x r := by
    rcases Fin.eq_self_or_eq_succAbove r k with rfl | ⟨i, rfl⟩
    · rw [Fin.insertNth_apply_same, Real.exp_zero, div_self (hx _).ne']
    · rw [Fin.insertNth_apply_succAbove, additive, Real.exp_log (div_pos (hx _) (hx _))]
  show Real.exp (r.insertNth (α := fun _ => ℝ) 0 (additive r x) j) / _ = _
  simp only [h, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (hx r).ne' _ _

/-- The points of the standard simplex that are given by log-ratios are those with positive
coordinates, and different log-ratios give different points. -/
theorem logistic_injective_range : Function.Injective (logistic r) ∧
    Set.range (logistic r) = {p | ∀ j, 0 < p j} := by
  refine ⟨fun y z h => by rw [← additive_logistic r y, h, additive_logistic], ?_⟩
  ext p
  refine ⟨?_, fun hp => ⟨additive r p, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact logistic_pos r y
  · ext j
    rw [logistic_additive r p hp j, stdSimplex.sum_eq_one, div_one]

/-- For two parts the additive logistic transformation is the logistic function. -/
theorem logistic_two_parts (t : ℝ) : logistic 0 (fun _ : Fin 1 => t) 1 = Real.sigmoid t := by
  show Real.exp t / ∑ k, Real.exp ((0 : Fin 2).insertNth (α := fun _ => ℝ) 0 (fun _ => t) k) = _
  rw [Fin.sum_univ_two]
  show Real.exp t / (Real.exp 0 + Real.exp t) = _
  rw [Real.sigmoid, Real.exp_zero, Real.exp_neg]
  field_simp
  ring

/-- Passing from the reference part `r` to another part `s` subtracts the coordinate of `s`. -/
theorem additive_reference (s : Fin n) (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 < x j) (i : Fin n)
    (k : Fin n) (hk : (r.succAbove s).succAbove k = r.succAbove i) :
    additive (r.succAbove s) x k = additive r x i - additive r x s := by
  simp only [additive, hk, Real.log_div (hx _).ne' (hx _).ne']
  ring

end LogRatioSanity
