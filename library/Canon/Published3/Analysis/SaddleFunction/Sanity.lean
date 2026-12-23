/-
Examples and properties of strict saddle functions.
-/
import Canon.Lemmas.Links3.Analysis.SaddleFunction
import Canon.Published3.Analysis.SaddleFunction
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for strict saddle functions

* Examples: `|y|² - |x|²` in any number of variables; `y² - x² + c x y` for every `c`; `y⁴ - x²`,
  whose second derivative is not definite; `y² + |y| - x²`, which is not differentiable; and
  `x y² - x²` for positive `x`.
* Non-examples: `x y`, `x² - y²`, `x² + y²`, `-(x² + y²)`, `x y² - x²` for all `x`, and domains that
  are not convex.
* The criterion by second derivatives, in any number of variables and for two real variables.
* Critical points are saddle points, and there is at most one saddle point.
* Exchange of the variables and of the sign.
-/

namespace Published3.IsStrictSaddleOn
namespace Sanity

open Set SecondDerivative

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {U : Set E} {V : Set F}

/-- Law: exchange of the two variables and of the sign. -/
theorem neg_swap_iff :
    IsStrictSaddleOn (fun q : F × E => -f q.swap) V U ↔ IsStrictSaddleOn f U V :=
  ⟨fun h => by simpa using h.neg_swap, fun h => h.neg_swap⟩

/-- Law: on open convex sets, a function of class `C²` whose second derivative is negative definite
in the first variable and positive definite in the second is a strict saddle function. -/
theorem of_second_derivative (hU : IsOpen U) (hV : IsOpen V) (hU' : Convex ℝ U) (hV' : Convex ℝ V)
    (hf : ContDiffOn ℝ 2 f (U ×ˢ V))
    (h₁ : ∀ p ∈ U ×ˢ V, ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ f) p (u, 0) (u, 0) < 0)
    (h₂ : ∀ p ∈ U ×ˢ V, ∀ v : F, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p (0, v) (0, v)) :
    IsStrictSaddleOn f U V :=
  isStrictSaddleOn_of_fderiv hU' hV'
    (fun _ hp => hf.contDiffAt ((hU.prod hV).mem_nhds hp)) h₁ h₂

/-- Law: at a critical point `(x, y)` the function takes its maximum over the first variable and its
minimum over the second. -/
theorem critical_point (h : IsStrictSaddleOn f U V) {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ V)
    (hc : HasFDerivAt f (0 : E × F →L[ℝ] ℝ) (x, y)) :
    ∀ x' ∈ U, ∀ y' ∈ V, f (x', y) ≤ f (x, y') :=
  fun x' hx' y' hy' => h.isSaddlePointOn hx hy hc y' hy' x' hx'

/-- Law: a strict saddle function has at most one saddle point. -/
theorem saddle_point_unique (h : IsStrictSaddleOn f U V) {p q : E × F} (hp : p ∈ U ×ˢ V)
    (hq : q ∈ U ×ˢ V) (hp1 : IsSaddlePointOn V U (fun y x => f (x, y)) p.2 p.1)
    (hq1 : IsSaddlePointOn V U (fun y x => f (x, y)) q.2 q.1) : p = q := by
  have h1 := hp1 _ hp.2 _ hq.1
  have h2 := hp1 _ hq.2 _ hp.1
  have h3 := hq1 _ hq.2 _ hp.1
  have h4 := hq1 _ hp.2 _ hq.1
  refine Prod.ext ?_ ?_
  · refine (h.strictConcaveOn _ hp.2).eq_of_isMaxOn (fun w hw => hp1 _ hp.2 _ hw) (fun w hw => ?_)
      hp.1 hq.1
    exact (hp1 _ hp.2 _ hw).trans (h2.trans (h3.trans h4))
  · refine (h.strictConvexOn _ hp.1).eq_of_isMinOn (fun w hw => hp1 _ hw _ hp.1) (fun w hw => ?_)
      hp.2 hq.2
    exact (h3.trans (h4.trans h1)).trans (hp1 _ hw _ hp.1)

end General

/-- Law: for two real variables it is enough that the second derivative in the first one is negative
and the second derivative in the second one is positive. -/
theorem of_deriv {f : ℝ × ℝ → ℝ} {U V : Set ℝ} (hU : Convex ℝ U) (hV : Convex ℝ V)
    (hf : ContinuousOn f (U ×ˢ V)) (h₁ : ∀ x ∈ U, ∀ y ∈ V, deriv^[2] (fun s => f (s, y)) x < 0)
    (h₂ : ∀ x ∈ U, ∀ y ∈ V, 0 < deriv^[2] (fun t => f (x, t)) y) : IsStrictSaddleOn f U V :=
  ⟨hU, hV, fun y hy => strictConcaveOn_of_deriv2_neg' hU
      (hf.comp (by fun_prop) fun _ hx => ⟨hx, hy⟩) fun x hx => h₁ x hx y hy,
    fun x hx => strictConvexOn_of_deriv2_pos' hV
      (hf.comp (by fun_prop) fun _ hy => ⟨hx, hy⟩) fun y hy => h₂ x hx y hy⟩

/-- Example: `|y|² - |x|²` is a strict saddle function, in any number of variables. -/
theorem norm_sq_sub_norm_sq (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsStrictSaddleOn (fun p : E × F => ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) univ univ := by
  have hc : ContDiff ℝ 2 fun p : E × F => ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  refine isStrictSaddleOn_of_fderiv convex_univ convex_univ (fun _ _ => hc.contDiffAt)
    (fun p _ u hu => ?_) fun p _ v hv => ?_
  · rw [apply_self_of_line (a := ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) (b := -(2 * inner ℝ p.1 u))
      (c := -‖u‖ ^ 2) (d := 0) hc.contDiffAt fun s => by
        simp [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow]; ring]
    have := norm_pos_iff.2 hu
    nlinarith
  · rw [apply_self_of_line (a := ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) (b := 2 * inner ℝ p.2 v)
      (c := ‖v‖ ^ 2) (d := 0) hc.contDiffAt fun s => by
        simp [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow]; ring]
    have := norm_pos_iff.2 hv
    positivity

/-- Example: a mixed term does not matter, `y² - x² + c x y` is a strict saddle function. -/
theorem sq_sub_sq_add_mul (c : ℝ) :
    IsStrictSaddleOn (fun p : ℝ × ℝ => p.2 ^ 2 - p.1 ^ 2 + c * (p.1 * p.2)) univ univ := by
  have h2 : StrictConvexOn ℝ univ fun x : ℝ => x ^ 2 := even_two.strictConvexOn_pow two_ne_zero
  have hl (a b : ℝ) : ConvexOn ℝ univ fun x : ℝ => a * x + b :=
    ((LinearMap.mul ℝ ℝ a).convexOn convex_univ).add_const b
  have hl' (a b : ℝ) : ConcaveOn ℝ univ fun x : ℝ => a * x + b :=
    ((LinearMap.mul ℝ ℝ a).concaveOn convex_univ).add_const b
  refine ⟨convex_univ, convex_univ, fun y _ => ?_, fun x _ => ?_⟩
  · refine (h2.neg.add_concaveOn (hl' (c * y) (y ^ 2))).congr fun x _ => ?_
    simp
    ring
  · refine (h2.add_convexOn (hl (c * x) (-x ^ 2))).congr fun y _ => ?_
    simp
    ring

/-- Example: `y⁴ - x²` is a strict saddle function, although its second derivative in `y` vanishes
where `y = 0`. -/
theorem pow_four_sub_sq : IsStrictSaddleOn (fun p : ℝ × ℝ => p.2 ^ 4 - p.1 ^ 2) univ univ := by
  have h2 : StrictConvexOn ℝ univ fun x : ℝ => x ^ 2 := even_two.strictConvexOn_pow two_ne_zero
  have h4 : StrictConvexOn ℝ univ fun x : ℝ => x ^ 4 :=
    Even.strictConvexOn_pow (by decide) four_ne_zero
  refine ⟨convex_univ, convex_univ, fun y _ => ?_, fun x _ => ?_⟩
  · simp only [sub_eq_neg_add]
    exact h2.neg.add_const (y ^ 4)
  · simp only [sub_eq_add_neg]
    exact h4.add_const (-x ^ 2)

/-- Example: `y² + |y| - x²` is a strict saddle function, although it is not differentiable. -/
theorem sq_add_abs_sub_sq :
    IsStrictSaddleOn (fun p : ℝ × ℝ => p.2 ^ 2 + |p.2| - p.1 ^ 2) univ univ := by
  have h2 : StrictConvexOn ℝ univ fun x : ℝ => x ^ 2 := even_two.strictConvexOn_pow two_ne_zero
  have h1 : ConvexOn ℝ univ fun x : ℝ => |x| := convexOn_norm convex_univ
  refine ⟨convex_univ, convex_univ, fun y _ => ?_, fun x _ => ?_⟩
  · simp only [sub_eq_neg_add]
    exact h2.neg.add_const (y ^ 2 + |y|)
  · simp only [sub_eq_add_neg]
    exact (h2.add_convexOn h1).add_const (-x ^ 2)

/-- Non-example: `x y` has a saddle at the origin, but it is linear in each variable. -/
theorem not_mul : ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.1 * p.2) univ univ := fun h => by
  have := (h.strictConvexOn 0 trivial).2 (mem_univ 0) (mem_univ 1) zero_ne_one one_half_pos
    one_half_pos (by norm_num)
  norm_num at this

/-- Non-example: `x² - y²`, where the variables have exchanged their roles. -/
theorem not_sq_sub_sq : ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) univ univ :=
  fun h => by
    have := (h.strictConvexOn 0 trivial).2 (mem_univ 0) (mem_univ 1) zero_ne_one one_half_pos
      one_half_pos (by norm_num)
    norm_num at this

/-- Non-example: a function with a minimum or a maximum, `x² + y²` or its negative. -/
theorem not_sq_add_sq : ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) univ univ ∧
    ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => -(p.1 ^ 2 + p.2 ^ 2)) univ univ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.strictConcaveOn 0 trivial).2 (mem_univ 0) (mem_univ 1) zero_ne_one one_half_pos
      one_half_pos (by norm_num)
    norm_num at this
  · have := (h.strictConvexOn 0 trivial).2 (mem_univ 0) (mem_univ 1) zero_ne_one one_half_pos
      one_half_pos (by norm_num)
    norm_num at this

/-- `x y² - x²` is a strict saddle function for positive `x`, but not for all `x`: where `x` is
negative it is concave in `y`. -/
theorem mul_sq_sub_sq :
    IsStrictSaddleOn (fun p : ℝ × ℝ => p.1 * p.2 ^ 2 - p.1 ^ 2) (Ioi 0) univ ∧
      ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.1 * p.2 ^ 2 - p.1 ^ 2) univ univ := by
  have h2 : StrictConvexOn ℝ univ fun x : ℝ => x ^ 2 := even_two.strictConvexOn_pow two_ne_zero
  refine ⟨⟨convex_Ioi 0, convex_univ, fun y _ => ?_, fun x hx => ?_⟩, fun h => ?_⟩
  · refine ((h2.subset (subset_univ _) (convex_Ioi 0)).neg.add_concaveOn
      ((LinearMap.mul ℝ ℝ (y ^ 2)).concaveOn (convex_Ioi 0))).congr fun x _ => ?_
    simp
    ring
  · refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩
    have := mul_lt_mul_of_pos_left (h2.2 (mem_univ y) (mem_univ z) hyz ha hb hab) hx
    simp only [smul_eq_mul] at this ⊢
    linear_combination this + x ^ 2 * hab
  · have := (h.strictConvexOn (-1) trivial).2 (mem_univ 0) (mem_univ 1) zero_ne_one one_half_pos
      one_half_pos (by norm_num)
    norm_num at this

/-- Non-example: the domain of the first variable has to be convex, even if that of the second one
is empty. -/
theorem not_compl_singleton (V : Set ℝ) :
    ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.2 ^ 2 - p.1 ^ 2) {0}ᶜ V := fun h => by
  have := h.convex_left (x := -1) (by simp) (y := 1) (by simp) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Non-example: the domain of the second variable has to be convex, even if that of the first one
is empty. -/
theorem not_compl_singleton_right (U : Set ℝ) :
    ¬ IsStrictSaddleOn (fun p : ℝ × ℝ => p.2 ^ 2 - p.1 ^ 2) U {0}ᶜ := fun h => by
  have := h.convex_right (x := -1) (by simp) (y := 1) (by simp) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end Sanity
end Published3.IsStrictSaddleOn
