import Canon.PrincipalGraph.IndexBelowFive
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.Norm.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the graphs of the exotic subfactors of index below five

Edges, degrees, distances from the base vertex, closed walks at the base vertex, and for each
graph a positive eigenvector of the adjacency matrix whose eigenvalue has the index as square. For
the extended Haagerup pair the squared norms of both graphs are the number
`8/3 + 2/3 Re ∛((13/2)(-5 - 3i√3))`, which lies strictly between `4` and `5`.
-/

namespace PointedGraph.IndexBelowFiveSanity

theorem extendedHaagerup_shape :
    (∀ v, extendedHaagerup.adj extendedHaagerup.base v = if v = 1 then 1 else 0) ∧
      (∑ v, ∑ w, extendedHaagerup.adj v w = 26) ∧
      (∀ v, ∑ w, extendedHaagerup.adj v w = 3 ↔ v = 7) ∧
      ∀ v, ∑ w, extendedHaagerup.adj v w = 1 ↔ v = 0 ∨ v = 10 ∨ v = 13 := by decide +kernel

/-- The depth is ten and the supertransitivity seven. -/
theorem extendedHaagerup_walks : ∀ (k : Fin 12) (v : Fin 14),
    (Matrix.of extendedHaagerup.adj ^ k.val) extendedHaagerup.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 9, 10] v + 2 * j.val := by
  decide +kernel

theorem extendedHaagerupDual_shape :
    (∀ v, extendedHaagerupDual.adj extendedHaagerupDual.base v = if v = 1 then 1 else 0) ∧
      (∑ v, ∑ w, extendedHaagerupDual.adj v w = 22) ∧
      (∀ v, ∑ w, extendedHaagerupDual.adj v w = 3 ↔ v = 7 ∨ v = 8) ∧
      ∀ v, ∑ w, extendedHaagerupDual.adj v w = 1 ↔ v = 0 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by
  decide +kernel

theorem extendedHaagerupDual_walks : ∀ (k : Fin 12) (v : Fin 12),
    (Matrix.of extendedHaagerupDual.adj ^ k.val) extendedHaagerupDual.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9] v + 2 * j.val := by
  decide +kernel

/-- The principal and dual principal graph of one subfactor have equally many closed walks at
the base vertices. -/
theorem extendedHaagerup_pair_walks : ∀ k : Fin 11,
    (Matrix.of extendedHaagerup.adj ^ (2 * k.val)) extendedHaagerup.base extendedHaagerup.base =
      (Matrix.of extendedHaagerupDual.adj ^ (2 * k.val)) extendedHaagerupDual.base
        extendedHaagerupDual.base := by
  decide +kernel

/-- The index of the extended Haagerup subfactor, `8/3 + 2/3 Re ∛((13/2)(-5 - 3i√3))`, lies in
`(4, 5)` and is a root of `x³ - 8 x² + 17 x - 5`. -/
theorem extendedHaagerupIndex_spec :
    let x : ℝ := 8 / 3 + 2 / 3 *
      (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re
    x ^ 3 - 8 * x ^ 2 + 17 * x - 5 = 0 ∧ 4 < x ∧ x < 5 := by
  intro x
  set z : ℂ := (13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ)) with hz
  set w : ℂ := z ^ (1 / 3 : ℂ) with hw
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : z.re = -(65 / 2) := by simp [hz]; norm_num
  have him : z.im = -(39 / 2 * √3) := by simp [hz]; ring
  have hz0 : z ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  have hw3 : w ^ 3 = z := by
    rw [hw, one_div]
    exact Complex.cpow_nat_inv_pow z (by norm_num)
  have e := Complex.ext_iff.1 hw3
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hre, him] at e
  have hn : w.re ^ 2 + w.im ^ 2 = 13 := by
    have h1 : Complex.normSq w ^ 3 = 13 ^ 3 := by
      rw [← map_pow, hw3, Complex.normSq_apply, hre, him]
      nlinarith
    have := (pow_left_inj₀ (Complex.normSq_nonneg w) (by norm_num) (by norm_num)).1 h1
    rw [Complex.normSq_apply] at this
    linarith
  have hcubic : 8 * w.re ^ 3 - 78 * w.re + 65 = 0 := by
    linear_combination 2 * e.1 + 6 * w.re * hn
  -- the argument of the cube root is at most `π / 3` in absolute value
  have hpos : √13 / 2 ≤ w.re := by
    have hθ : |Complex.arg z / 3| ≤ Real.pi / 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      gcongr
      exact Complex.abs_arg_le_pi z
    have hcos : 1 / 2 ≤ Real.cos (Complex.arg z / 3) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (Complex.arg z / 3)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ
    have hwre : w.re = ‖w‖ * Real.cos (Complex.arg z / 3) := by
      rw [hw, Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.norm_exp]
      congr 1
      congr 1
      simp [Complex.log_im]
      ring
    have hnorm : ‖w‖ = √13 := by
      rw [Complex.norm_def, Complex.normSq_apply, show w.re * w.re + w.im * w.im = 13 by linarith]
    rw [hwre, hnorm]
    nlinarith [Real.sqrt_nonneg 13]
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13' : (36 : ℝ) / 10 ≤ √13 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : 2 < w.re := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (le_trans h13' (by linarith : √13 ≤ 2 * w.re)))
      (sub_nonneg.2 (not_lt.1 h))]
  have h3' : w.re < 3 := by nlinarith [sq_nonneg w.im]
  refine ⟨?_, ?_, ?_⟩
  · show (8 / 3 + 2 / 3 * w.re) ^ 3 - 8 * (8 / 3 + 2 / 3 * w.re) ^ 2 +
      17 * (8 / 3 + 2 / 3 * w.re) - 5 = 0
    linear_combination (1 / 27 : ℝ) * hcubic
  · show 4 < 8 / 3 + 2 / 3 * w.re
    linarith
  · show 8 / 3 + 2 / 3 * w.re < 5
    linarith

/-- Positive eigenvectors of the two graphs of the extended Haagerup pair: both squared norms are
the root above `4` of `x³ - 8 x² + 17 x - 5`. -/
theorem graphNorm_extendedHaagerup_of_root {d : ℝ} (hd : 0 ≤ d)
    (hx : (d ^ 2) ^ 3 - 8 * (d ^ 2) ^ 2 + 17 * d ^ 2 - 5 = 0) (h4 : 4 < d ^ 2) :
    extendedHaagerup.graphNorm = ENNReal.ofReal d ∧
      extendedHaagerupDual.graphNorm = ENNReal.ofReal d := by
  have hd0 : 0 < d := by nlinarith
  have q2 : 0 < d ^ 2 - 1 := by linarith
  have q3 : 0 < d ^ 2 - 2 := by linarith
  have q4 : 0 < d ^ 4 - 3 * d ^ 2 + 1 := by nlinarith
  have q5 : 0 < d ^ 4 - 4 * d ^ 2 + 3 := by nlinarith
  have q6 : 0 < d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := by nlinarith [mul_pos q2 q5]
  have q7 : 0 < d ^ 6 - 6 * d ^ 4 + 10 * d ^ 2 - 4 := by nlinarith
  have q9 : 0 < d ^ 8 - 8 * d ^ 6 + 21 * d ^ 4 - 20 * d ^ 2 + 5 := by nlinarith
  let p3 := d * (d ^ 2 - 2)
  let p7 := d * (d ^ 6 - 6 * d ^ 4 + 10 * d ^ 2 - 4)
  let u : Fin 14 → ℝ := ![p3, p3 * d, p3 * (d ^ 2 - 1), p3 * p3, p3 * (d ^ 4 - 3 * d ^ 2 + 1),
    p3 * (d * (d ^ 4 - 4 * d ^ 2 + 3)), p3 * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1), p3 * p7,
    p7 * (d ^ 2 - 1), p7 * d, p7, p7 * (d ^ 2 - 1), p7 * d, p7]
  let p9 := d * (d ^ 8 - 8 * d ^ 6 + 21 * d ^ 4 - 20 * d ^ 2 + 5)
  let v : Fin 12 → ℝ := ![d ^ 2, d ^ 2 * d, d ^ 2 * (d ^ 2 - 1), d ^ 2 * p3,
    d ^ 2 * (d ^ 4 - 3 * d ^ 2 + 1), d ^ 2 * (d * (d ^ 4 - 4 * d ^ 2 + 3)),
    d ^ 2 * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1), d ^ 2 * p7, d * p9, d * p7, p9, p9]
  have hp3 : 0 < p3 := mul_pos hd0 q3
  have hp7 : 0 < p7 := mul_pos hd0 q7
  have hp9 : 0 < p9 := mul_pos hd0 q9
  refine ⟨graphNorm_eq_of_pos_eigenvector _ u (fun k => ?_) (lam := d) (fun k => ?_),
    graphNorm_eq_of_pos_eigenvector _ v (fun k => ?_) (lam := d) (fun k => ?_)⟩
  · fin_cases k <;>
      simp [u, hp3, hp7, hd0, q2, q4, q5, q6]
  · fin_cases k <;>
      simp [u, p3, p7, Fin.sum_univ_succ, extendedHaagerup, ofSimpleGraph,
        SimpleGraph.adjMatrix_apply] <;>
      first
        | ring1
        | linear_combination (-d * (d ^ 4 - 3 * d ^ 2 + 2)) * hx
  · fin_cases k <;>
      simp [v, hp3, hp7, hp9, hd0, q2, q4, q5, q6]
  · fin_cases k <;>
      simp [v, p3, p7, p9, Fin.sum_univ_succ, extendedHaagerupDual, ofSimpleGraph,
        SimpleGraph.adjMatrix_apply] <;>
      first
        | ring1
        | linear_combination (-d * (d ^ 4 - 3 * d ^ 2 + 2)) * hx

/-- **The squared norm of both graphs of the extended Haagerup pair is the listed index**
`8/3 + 2/3 Re ∛((13/2)(-5 - 3i√3))`. -/
theorem graphNorm_extendedHaagerup_sq :
    extendedHaagerup.graphNorm ^ 2 = ENNReal.ofReal (8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
      extendedHaagerupDual.graphNorm ^ 2 = ENNReal.ofReal (8 / 3 + 2 / 3 *
        (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) := by
  obtain ⟨hx, h4, -⟩ := extendedHaagerupIndex_spec
  set x : ℝ := 8 / 3 + 2 / 3 *
    (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re
  have hs : √x ^ 2 = x := Real.sq_sqrt (by linarith)
  obtain ⟨h₁, h₂⟩ := graphNorm_extendedHaagerup_of_root (Real.sqrt_nonneg x)
    (by rw [hs]; exact hx) (by rw [hs]; exact h4)
  rw [h₁, h₂, ← ENNReal.ofReal_pow (Real.sqrt_nonneg x), hs]
  exact ⟨rfl, rfl⟩

theorem ghj3311_shape :
    (∀ v, ghj3311.adj ghj3311.base v = if v = 1 then 1 else 0) ∧
      (∑ v, ∑ w, ghj3311.adj v w = 16) ∧
      (∀ v, ∑ w, ghj3311.adj v w = 4 ↔ v = 3) ∧
      ∀ v, ∑ w, ghj3311.adj v w = 1 ↔ v = 0 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by decide +kernel

/-- The squared norm of 3311 is `3 + √3`: it has a positive eigenvector whose eigenvalue `d`
has `d ^ 2 = 3 + √3`. -/
theorem ghj3311_eigenvector (d : ℝ) (hd : d ^ 2 = 3 + Real.sqrt 3) :
    ∀ v : Fin 9, ∑ w, (ghj3311.adj v w : ℝ) *
        ![1, d, d ^ 2 - 1, d * (d ^ 2 - 2), d ^ 2 - 1, d, 1, d ^ 2 - 2, d ^ 2 - 2] w =
      d * ![1, d, d ^ 2 - 1, d * (d ^ 2 - 2), d ^ 2 - 1, d, 1, d ^ 2 - 2, d ^ 2 - 2] v := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro v
  fin_cases v <;> simp [Fin.sum_univ_succ, ghj3311, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
    first
      | ring1
      | linear_combination (-(d ^ 2) + 3 - Real.sqrt 3) * hd - h3

theorem izumi2221_shape :
    (∀ v, izumi2221.adj izumi2221.base v = if v = 1 then 1 else 0) ∧
      (∑ v, ∑ w, izumi2221.adj v w = 14) ∧
      (∀ v, ∑ w, izumi2221.adj v w = 4 ↔ v = 2) ∧
      ∀ v, ∑ w, izumi2221.adj v w = 1 ↔ v = 0 ∨ v = 4 ∨ v = 6 ∨ v = 7 := by decide +kernel

/-- The squared norm of 2221 is `(5 + √21) / 2`: it has a positive eigenvector whose eigenvalue
`d` has that square. -/
theorem izumi2221_eigenvector (d : ℝ) (hd : d ^ 2 = (5 + Real.sqrt 21) / 2) :
    ∀ v : Fin 8, ∑ w, (izumi2221.adj v w : ℝ) *
        ![d, d ^ 2, d * (d ^ 2 - 1), d ^ 2, d, d ^ 2, d, d ^ 2 - 1] w =
      d * ![d, d ^ 2, d * (d ^ 2 - 1), d ^ 2, d, d ^ 2, d, d ^ 2 - 1] v := by
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  intro v
  fin_cases v <;> simp [Fin.sum_univ_succ, izumi2221, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
    first
      | ring1
      | linear_combination (-(d ^ 2) + (5 - Real.sqrt 21) / 2) * hd - (1 / 4 : ℝ) * h21

/-- The first graph of the extended Haagerup pair is not that of the Haagerup pair. -/
theorem extendedHaagerup_not_isomorphic :
    ¬ extendedHaagerup.Isomorphic haagerup := by
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp at this

end PointedGraph.IndexBelowFiveSanity
