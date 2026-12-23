/-
Tests for the torus of revolution.
-/
import Canon.Published2.Torus.Revolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the torus of revolution

The zeros of the defining function are the points at distance `r` from the centre circle, and those
of the usual parametrisation; the polynomial equation of the torus; the function is smooth off the
axis, with a derivative that vanishes nowhere on the torus; some values.
-/

namespace Published2.TorusOfRevolution.Sanity

open Real

variable {R r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The circle of radius `R` about the origin in the horizontal plane. -/
def centreCircle (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 ^ 2 + y 1 ^ 2 = R ^ 2 ∧ y 2 = 0}

/-- The distance of a point from the centre circle. -/
theorem infDist_centreCircle (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist x (centreCircle R) = √((√(x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2) := by
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  have hρ := Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)
  set ρ := √(x 0 ^ 2 + x 1 ^ 2)
  -- a nearest point of the circle
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ centreCircle R, dist x y = √((ρ - R) ^ 2 + x 2 ^ 2) := by
    rcases hρ.eq_or_lt with h | h
    · refine ⟨!₂[R, 0, 0], ⟨by simp, by simp⟩, ?_⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      congr 1
      have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      simp [Real.dist_eq, sq_abs, ← h, h₀, h₁]
    · refine ⟨!₂[R * x 0 / ρ, R * x 1 / ρ, 0], ⟨?_, by simp⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        linear_combination -R ^ 2 * hs
      · rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        congr 1
        simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        linear_combination -(ρ - R) ^ 2 * hs
  apply le_antisymm
  · rw [← hxy]
    exact Metric.infDist_le_dist_of_mem hy
  · refine (Metric.le_infDist ⟨y, hy⟩).2 fun z hz => ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.dist_eq, sq_abs, hz.2]
    have h : x 0 * z 0 + x 1 * z 1 ≤ ρ * R := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hρ hR)
      nlinarith [sq_nonneg (x 0 * z 1 - x 1 * z 0), hz.1]
    nlinarith [hz.1]

/-- The zeros of the defining function are the points at distance `r` from the centre circle. -/
theorem equation_eq_zero_iff_infDist (hR : 0 ≤ R) (hr : 0 ≤ r) :
    equation R r x = 0 ↔ Metric.infDist x (centreCircle R) = r := by
  rw [infDist_centreCircle hR, Real.sqrt_eq_iff_eq_sq (by positivity) hr, equation, sub_eq_zero]

/-- The function is negative at the points at distance less than `r` from the centre circle. -/
theorem equation_neg_iff_infDist (hR : 0 ≤ R) (hr : 0 < r) :
    equation R r x < 0 ↔ Metric.infDist x (centreCircle R) < r := by
  rw [infDist_centreCircle hR, Real.sqrt_lt' hr, equation, sub_neg]

/-- The usual parametrisation: a vertical circle of radius `r` about a point at distance `R` from
the axis, turned by the angle `v` about the axis. -/
theorem equation_eq_zero_iff_exists (hr : 0 < r) (h : r < R) :
    equation R r x = 0 ↔
      ∃ u v : ℝ, x = !₂[(R + r * cos u) * cos v, (R + r * cos u) * sin v, r * sin u] := by
  have angle : ∀ {a b s : ℝ}, 0 ≤ s → a ^ 2 + b ^ 2 = s ^ 2 →
      ∃ u, a = s * cos u ∧ b = s * sin u := by
    intro a b s hs hab
    have hn : ‖(⟨a, b⟩ : ℂ)‖ = s := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hab, Real.sqrt_sq hs]
    exact ⟨Complex.arg ⟨a, b⟩, by rw [← hn, Complex.norm_mul_cos_arg],
      by rw [← hn, Complex.norm_mul_sin_arg]⟩
  constructor
  · intro hx
    obtain ⟨u, hu, hu'⟩ := angle hr.le (sub_eq_zero.1 hx)
    obtain ⟨v, hv, hv'⟩ := angle (Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2))
      (Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))).symm
    have hρ : √(x 0 ^ 2 + x 1 ^ 2) = R + r * cos u := by linarith
    rw [hρ] at hv hv'
    refine ⟨u, v, ?_⟩
    ext i
    fin_cases i
    exacts [hv, hv', hu']
  · rintro ⟨u, v, rfl⟩
    have h₁ : 0 ≤ R + r * cos u := by nlinarith [neg_one_le_cos u]
    have h₂ : ((R + r * cos u) * cos v) ^ 2 + ((R + r * cos u) * sin v) ^ 2 =
        (R + r * cos u) ^ 2 := by
      linear_combination (R + r * cos u) ^ 2 * sin_sq_add_cos_sq v
    simp only [equation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h₂,
      Real.sqrt_sq h₁]
    linear_combination r ^ 2 * sin_sq_add_cos_sq u

/-- The equation of degree four of the torus. -/
theorem equation_eq_zero_iff_quartic (hr : 0 < r) (h : r < R) :
    equation R r x = 0 ↔
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + R ^ 2 - r ^ 2) ^ 2 = 4 * R ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  have hρ := Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)
  have hpos : 0 < (√(x 0 ^ 2 + x 1 ^ 2) + R) ^ 2 + x 2 ^ 2 - r ^ 2 := by nlinarith [sq_nonneg (x 2)]
  have key : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + R ^ 2 - r ^ 2) ^ 2 - 4 * R ^ 2 * (x 0 ^ 2 + x 1 ^ 2) =
      equation R r x * ((√(x 0 ^ 2 + x 1 ^ 2) + R) ^ 2 + x 2 ^ 2 - r ^ 2) := by
    rw [equation]
    generalize √(x 0 ^ 2 + x 1 ^ 2) = ρ at hs
    rw [← hs]
    ring
  rw [← sub_eq_zero (b := 4 * R ^ 2 * _), key, mul_eq_zero, or_iff_left hpos.ne']

/-- The function is smooth off the axis. -/
theorem contDiffAt_equation (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (equation R r) x := by
  unfold equation
  have h : ∀ i : Fin 3, ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) => y i) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  exact ((((((h 0).pow 2).add ((h 1).pow 2)).sqrt hx).sub contDiffAt_const).pow 2).add
    ((h 2).pow 2) |>.sub contDiffAt_const

/-- The value zero is regular: the derivative vanishes nowhere on the torus. -/
theorem fderiv_equation_ne_zero (hr : 0 < r) (h : r < R) (hx : equation R r x = 0) :
    fderiv ℝ (equation R r) x ≠ 0 := by
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  have hρ : 0 < √(x 0 ^ 2 + x 1 ^ 2) := by
    have h₁ : (√(x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 - r ^ 2 = 0 := hx
    nlinarith [sq_nonneg (x 2), Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  have hd : DifferentiableAt ℝ (equation R r) x :=
    (contDiffAt_equation (n := 1) (by rw [← hs]; positivity)).differentiableAt one_ne_zero
  rw [equation] at hx
  set ρ := √(x 0 ^ 2 + x 1 ^ 2) with hρ'
  intro h₀
  -- move away from the nearest point of the centre circle
  let y : EuclideanSpace ℝ (Fin 3) := !₂[(ρ - R) * x 0 / ρ, (ρ - R) * x 1 / ρ, x 2]
  have h₁ : HasDerivAt (fun t : ℝ => equation R r (x + t • y)) 0 0 := by
    have h₂ : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have h₃ : HasFDerivAt (equation R r) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (x + (0 : ℝ) • y) := by
      simpa [h₀] using hd.hasFDerivAt
    exact h₃.comp_hasDerivAt (0 : ℝ) h₂
  have h₂ : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * r ^ 2 - r ^ 2) (2 * r ^ 2) 0 := by
    have h₃ : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using ((h₃.fun_pow 2).mul_const (r ^ 2)).sub_const (r ^ 2)
  have h₃ : (fun t : ℝ => equation R r (x + t • y)) =ᶠ[nhds 0]
      fun t : ℝ => (1 + t) ^ 2 * r ^ 2 - r ^ 2 := by
    have h₄ : ∀ᶠ t : ℝ in nhds 0, 0 < ρ + t * (ρ - R) := by
      refine ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ)) continuousAt_const ?_
        (by simpa using hρ)
      fun_prop
    filter_upwards [h₄] with t ht
    have h₅ : (x + t • y) 0 ^ 2 + (x + t • y) 1 ^ 2 = (ρ + t * (ρ - R)) ^ 2 := by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      linear_combination -hs
    rw [equation, h₅, Real.sqrt_sq ht.le]
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    linear_combination (1 + t) ^ 2 * hx
  have := h₁.unique (h₂.congr_of_eventuallyEq h₃)
  have := pow_pos hr 2
  linarith

/-- At the centre of the torus the function is `R² - r²`. -/
theorem equation_zero : equation R r 0 = R ^ 2 - r ^ 2 := by simp [equation]

/-- On the centre circle the function is `-r²`. -/
theorem equation_of_mem_centreCircle (hR : 0 ≤ R) (hx : x ∈ centreCircle R) :
    equation R r x = -r ^ 2 := by
  simp [equation, hx.1, hx.2, Real.sqrt_sq hR]

/-- The outermost, the innermost and the highest points of the torus with radii `2` and `1` on the
half-plane `x₀ > 0`, `x₁ = 0`. -/
theorem equation_two_one : equation 2 1 !₂[3, 0, 0] = 0 ∧ equation 2 1 !₂[1, 0, 0] = 0 ∧
    equation 2 1 !₂[2, 0, 1] = 0 ∧ equation 2 1 !₂[0, 0, 0] ≠ 0 := by
  have h₁ : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [equation, Matrix.cons_val] <;> norm_num [h₁, h₂]

end Published2.TorusOfRevolution.Sanity
