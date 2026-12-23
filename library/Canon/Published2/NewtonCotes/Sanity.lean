import Canon.Published2.NewtonCotes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tests of the closed Newton–Cotes formulas
-/

namespace Published2.NewtonCotes.Sanity

open Polynomial intervalIntegral

theorem node_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (node n) := by
  intro j k h
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h1 : ((j : ℕ) : ℝ) = (k : ℕ) := by
    simpa [node, div_left_inj' h0] using h
  exact Fin.ext (Nat.cast_injective h1)

theorem node_mem_Icc (n : ℕ) (k : Fin (n + 1)) : node n k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold node; positivity,
    div_le_one_of_le₀ (Nat.cast_le.2 (Nat.lt_succ_iff.1 k.2)) (Nat.cast_nonneg n)⟩

theorem node_zero (n : ℕ) : node n 0 = 0 := by simp [node]

theorem node_last {n : ℕ} (hn : n ≠ 0) : node n (Fin.last n) = 1 := by
  simp [node, hn]

/-- The nodes of Boole's rule. -/
theorem node_four : node 4 = ![0, 1 / 4, 1 / 2, 3 / 4, 1] := by
  ext k
  fin_cases k <;> norm_num [node]

/-- The formula of order `n` gives the integral of every polynomial of degree at most `n`. -/
theorem sum_weight_mul_eval {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∑ k, weight n k * p.eval (node n k) = ∫ x in (0 : ℝ)..1, p.eval x := by
  have hv : Set.InjOn (node n) (Finset.univ : Finset (Fin (n + 1))) :=
    (node_injective hn).injOn
  have hd : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  have h := Lagrange.eq_interpolate hv hd
  calc ∑ k, weight n k * p.eval (node n k)
      = ∑ k, ∫ x in (0 : ℝ)..1,
          p.eval (node n k) * (Lagrange.basis Finset.univ (node n) k).eval x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, weight, mul_comm]
    _ = ∫ x in (0 : ℝ)..1, ∑ k,
          p.eval (node n k) * (Lagrange.basis Finset.univ (node n) k).eval x := by
        refine (integral_finsetSum fun k _ => ?_).symm
        exact (continuous_const.mul (Polynomial.continuous _)).intervalIntegrable _ _
    _ = ∫ x in (0 : ℝ)..1, p.eval x := by
        refine integral_congr fun x _ => ?_
        conv_rhs => rw [h]
        simp [Lagrange.interpolate_apply, eval_finsetSum]

theorem sum_weight {n : ℕ} (hn : n ≠ 0) : ∑ k, weight n k = 1 := by
  simpa using sum_weight_mul_eval hn (p := 1) (by simp)

private theorem eval_basis (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    (Lagrange.basis Finset.univ (node n) k).eval x =
      ∏ j, if j = k then 1 else (node n k - node n j)⁻¹ * (x - node n j) := by
  rw [Lagrange.basis, eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [if_true, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]
  simp [Lagrange.basisDivisor]

private theorem weight_eq {n : ℕ} {k : Fin (n + 1)} (a b c d e : ℝ)
    (h : ∀ x, (∏ j, if j = k then 1 else (node n k - node n j)⁻¹ * (x - node n j)) =
      a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) :
    weight n k = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  have h1 : ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4)
      = a + b / 2 + c / 3 + d / 4 + e / 5 := by
    rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, integral_pow,
      integral_pow, integral_pow, integral_id]
    · norm_num
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← h1, weight]
  exact integral_congr fun x _ => by rw [eval_basis, h]

/-- The formula of order one is the trapezoidal rule. -/
theorem weight_one : weight 1 = ![1 / 2, 1 / 2] := by
  ext k
  fin_cases k
  · refine (weight_eq 1 (-1) 0 0 0 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 1 0 0 0 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]

theorem trapezoidal_integral_eq_sum (f : ℝ → ℝ) :
    trapezoidal_integral f 1 0 1 = ∑ k, weight 1 k * f (node 1 k) := by
  simp [weight_one, node, Fin.sum_univ_succ]
  ring

/-- The formula of order two is Simpson's rule. -/
theorem weight_two : weight 2 = ![1 / 6, 4 / 6, 1 / 6] := by
  ext k
  fin_cases k
  · refine (weight_eq 1 (-3) 2 0 0 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 4 (-4) 0 0 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 (-1) 2 0 0 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring

/-- The weights of Boole's rule. -/
theorem weight_four : weight 4 = ![7 / 90, 32 / 90, 12 / 90, 32 / 90, 7 / 90] := by
  ext k
  fin_cases k
  · refine (weight_eq 1 (-25 / 3) (70 / 3) (-80 / 3) (32 / 3) fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 16 (-208 / 3) 96 (-128 / 3) fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 (-12) 76 (-128) 64 fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 (16 / 3) (-112 / 3) (224 / 3) (-128 / 3) fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring
  · refine (weight_eq 0 (-1) (22 / 3) (-16) (32 / 3) fun x => ?_).trans (by norm_num)
    simp [node, Fin.prod_univ_succ]
    ring

/-- Boole's rule gives the integral of every polynomial of degree at most five. -/
theorem boole_exact {p : ℝ[X]} (hp : p.natDegree ≤ 5) :
    ∑ k, weight 4 k * p.eval (node 4 k) = ∫ x in (0 : ℝ)..1, p.eval x := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine (Fin.sum_univ_five _).trans ?_
  simp only [integral_const_mul, integral_pow, weight_four, node_four, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val]
  ring

/-- Boole's rule does not give the integral of `x ^ 6`. -/
theorem boole_pow_six :
    ∑ k, weight 4 k * node 4 k ^ 6 ≠ ∫ x in (0 : ℝ)..1, x ^ 6 := by
  rw [integral_pow, weight_four, node_four]
  norm_num [Fin.sum_univ_succ]

end Published2.NewtonCotes.Sanity
