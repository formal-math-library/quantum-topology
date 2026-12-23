/-
Tests for the standard linear flow.
-/
import Canon.Published2.Morse.GradientLike
import Canon.Published2.Morse.StandardFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The standard linear flow: tests

The velocity of the flow is the standard linear field of the same index. In the plane the orbits of
index one run along hyperbolas, and a point is computed. The points that tend to the origin are
those on the axes of the first `k` coordinates, and the quadratic function of index `k` increases
along the flow. The flow of index zero is the homothety with the factor `e^t`.
-/

namespace Published2.Morse.StandardFlow.Sanity

open Filter
open scoped Topology

variable {n : ℕ}

/-- A coordinate of a moved point. -/
theorem standardFlow_apply (k : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    standardFlow k t v i = Real.exp (if (i : ℕ) < k then -t else t) * v i :=
  rfl

/-- **The velocity of the flow is the standard linear field** of the same index. -/
theorem hasDerivAt_standardFlow (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => standardFlow k s v) (standardField k (standardFlow k t v)) t := by
  have h : HasDerivAt (fun s (i : Fin n) => standardFlow k s v i)
      (fun i => standardField k (standardFlow k t v) i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    by_cases h : (i : ℕ) < k
    · simpa [standardFlow_apply, standardField, h] using (hasDerivAt_neg t).exp.mul_const (v i)
    · simpa [standardFlow_apply, standardField, h] using (Real.hasDerivAt_exp t).mul_const (v i)
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.hasFDerivAt.comp_hasDerivAt t h

/-- In the plane the orbits of index one run along hyperbolas. -/
theorem standardFlow_mul (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    standardFlow 1 t v 0 * standardFlow 1 t v 1 = v 0 * v 1 := by
  have h : Real.exp (-t) * Real.exp t = 1 := by simp [← Real.exp_add]
  simp only [standardFlow_apply, Fin.val_zero, Fin.val_one, zero_lt_one, lt_irrefl, if_true,
    if_false]
  linear_combination v 0 * v 1 * h

/-- In the time `log 2` the point `(1, 1)` of the plane comes to `(1/2, 2)`. -/
theorem standardFlow_log_two :
    standardFlow 1 (Real.log 2) (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1 / 2, 2] := by
  ext i
  fin_cases i <;> simp [standardFlow_apply, Real.exp_neg, Real.exp_log]

/-- The points that tend to the origin are those on the axes of the first `k` coordinates. -/
theorem tendsto_standardFlow_iff (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t => standardFlow k t v) atTop (𝓝 0) ↔ ∀ i : Fin n, k ≤ i → v i = 0 := by
  constructor
  · intro h i hi
    by_contra hv
    have h1 : Tendsto (fun t => Real.exp t * v i) atTop (𝓝 0) := by
      simpa [standardFlow_apply, hi.not_gt, Function.comp_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).tendsto 0).comp h
    have h2 : Tendsto Real.exp atTop (𝓝 0) := by
      simpa [hv] using h1.mul_const (v i)⁻¹
    exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_exp_atTop 0 h2
  · intro h
    have h1 : Tendsto (fun t i => standardFlow k t v i) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      by_cases hi : (i : ℕ) < k
      · simpa [standardFlow_apply, hi] using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (v i)
      · simp [standardFlow_apply, h i (not_lt.1 hi)]
    exact ((PiLp.continuous_toLp 2 _).tendsto 0).comp h1

/-- The quadratic function of index `k` increases along the flow. -/
theorem monotone_quadratic (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Monotone fun t => ∑ i : Fin n,
      if (i : ℕ) < k then -standardFlow k t v i ^ 2 else standardFlow k t v i ^ 2 := by
  intro s t hst
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [standardFlow_apply, mul_pow]
  split_ifs
  · gcongr
  · gcongr

/-- The flow of index zero multiplies every point by `e^t`. -/
theorem standardFlow_zero (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    standardFlow 0 t v = Real.exp t • v := by
  ext i
  simp [standardFlow_apply]

end Published2.Morse.StandardFlow.Sanity
