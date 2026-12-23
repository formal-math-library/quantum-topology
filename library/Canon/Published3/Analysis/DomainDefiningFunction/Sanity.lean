/-
Tests for defining functions of domains.
-/
import Canon.Published3.Analysis.DomainDefiningFunction
import Canon.Published3.Manifold.DefiningFunction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for `Published3.IsDomainDefiningFunction`

* Example: `‖x‖² - 1` for the unit ball of an inner product space.
* A smooth function whose differential vanishes at none of its zeros is a defining function of the
  set where it is negative.
* A defining function of a domain is a local defining function of the boundary.
* On the line each condition fails for some function that meets the others.
-/

namespace Published3

namespace DomainDefiningFunctionSanity

open Set Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E]

/-- Property. If `f` is smooth and its differential vanishes at none of its zeros, then `f` is a
defining function of the set of the points where it is negative. -/
theorem isDomainDefiningFunction_of_forall [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) : IsDomainDefiningFunction {x | f x < 0} univ f := by
  have hc : Continuous f := hf.continuous
  have key : ∀ x, f x = 0 ↔ x ∈ frontier {x | f x < 0} := by
    refine fun x => ⟨fun hx => ?_, fun hx => frontier_lt_subset_eq hc continuous_const hx⟩
    rw [(isOpen_lt hc continuous_const).frontier_eq]
    refine ⟨?_, fun h => h.ne hx⟩
    -- otherwise `x` would be a local minimum
    by_contra hcl
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hcl
    refine h x hx (IsLocalMin.fderiv_eq_zero (hcl.mono fun y hy => ?_))
    rw [hx]
    exact not_lt.1 hy
  exact ⟨isOpen_univ, subset_univ _, hf.contDiffOn, fun x _ => Iff.rfl, fun x _ => key x,
    fun x hx => h x ((key x).2 hx)⟩

/-- Example. The function `‖x‖² - 1` is a defining function of the unit ball. -/
theorem isDomainDefiningFunction_ball [InnerProductSpace ℝ E] :
    IsDomainDefiningFunction (ball (0 : E) 1) univ fun x => ‖x‖ ^ 2 - 1 := by
  have hball : ball (0 : E) 1 = {x | ‖x‖ ^ 2 - 1 < 0} := by
    ext x
    rw [mem_ball_zero_iff, mem_ofPred_eq, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)]
  rw [hball]
  refine isDomainDefiningFunction_of_forall ((contDiff_norm_sq ℝ).sub contDiff_const)
    fun x hx h => ?_
  have hd : HasFDerivAt (fun x : E => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1
  have h1 : (2 • innerSL ℝ x) x = 0 := by rw [← hd.fderiv, h]; rfl
  rw [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    sub_eq_zero.1 hx] at h1
  norm_num at h1

/-- Property. A defining function of a domain is a local defining function of its boundary, in the
sense of `Published3.LocalDefiningFunction`. -/
theorem exists_localDefiningFunction [NormedSpace ℝ E] {Ω U : Set E} {ρ : E → ℝ}
    (h : IsDomainDefiningFunction Ω U ρ) :
    ∃ f : LocalDefiningFunction 𝓘(ℝ, E) ℝ (frontier Ω), f.domain = U ∧ f.toFun = ρ := by
  refine ⟨⟨U, h.isOpen, ρ, h.contDiffOn.contMDiffOn, fun x hx => (h.zero_iff x hx).symm,
    fun x hx h0 => ⟨?_, ?_⟩⟩, rfl, rfl⟩
  · exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).mdifferentiableAt
  · rw [mfderiv_eq_fderiv]
    exact LinearMap.surjective (f := (fderiv ℝ ρ x).toLinearMap) fun h1 =>
      h.fderiv_ne_zero x ((h.zero_iff x hx).1 h0) (ContinuousLinearMap.coe_injective h1)

/-- Property. A domain with a defining function is open. -/
theorem isOpen_domain [NormedSpace ℝ E] {Ω U : Set E} {ρ : E → ℝ}
    (h : IsDomainDefiningFunction Ω U ρ) : IsOpen Ω := by
  have hΩ : Ω = U ∩ ρ ⁻¹' Iio 0 := by
    ext x
    exact ⟨fun hx => ⟨h.closure_subset (subset_closure hx),
      (h.neg_iff x (h.closure_subset (subset_closure hx))).2 hx⟩,
      fun hx => (h.neg_iff x hx.1).1 hx.2⟩
  rw [hΩ]
  exact h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio

/-! ### Functions on the line that fail one condition -/

/-- Non-example. The function `x² - 1` on the closed interval `[-1, 1]`, which is no neighbourhood
of the boundary. -/
theorem not_isDomainDefiningFunction_Icc :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) (Icc (-1) 1) fun x => x ^ 2 - 1 := by
  intro h
  have h1 := h.isOpen.interior_eq
  rw [interior_Icc] at h1
  exact (h1.symm.subset (left_mem_Icc.2 (by norm_num)) : (-1 : ℝ) ∈ Ioo (-1) 1).1.false

/-- Non-example. The function `x² - 1` on the open interval `(-1, 1)`, which does not hold the
boundary. -/
theorem not_isDomainDefiningFunction_Ioo :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) (Ioo (-1) 1) fun x => x ^ 2 - 1 := by
  intro h
  have h1 := h.closure_subset
  rw [closure_Ioo (by norm_num)] at h1
  exact (h1 (left_mem_Icc.2 (by norm_num))).1.false

/-- Non-example. The function `|x| - 1` is not smooth at `0`. -/
theorem not_isDomainDefiningFunction_abs :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) univ fun x => |x| - 1 := by
  intro h
  have h1 := (h.contDiffOn.contDiffAt Filter.univ_mem).differentiableAt (x := (0 : ℝ)) (by simp)
  exact not_differentiableAt_abs_zero (by simpa using h1.add_const (1 : ℝ))

/-- Non-example. The function `1 - x²` is positive inside. -/
theorem not_isDomainDefiningFunction_neg :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) univ fun x => 1 - x ^ 2 := by
  intro h
  have h1 := (h.neg_iff 0 trivial).2 ⟨by norm_num, by norm_num⟩
  norm_num at h1

/-- Non-example. The function `(x² - 1) (x - 2)²` vanishes at the point `2` too, which is no
boundary point. -/
theorem not_isDomainDefiningFunction_mul :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) univ fun x => (x ^ 2 - 1) * (x - 2) ^ 2 := by
  intro h
  have h1 := (h.zero_iff 2 trivial).1 (by norm_num)
  rw [frontier_Ioo (by norm_num)] at h1
  rcases h1 with h1 | h1 <;> norm_num at h1

/-- Non-example. The differential of `(x² - 1)³` vanishes on the boundary. -/
theorem not_isDomainDefiningFunction_cube :
    ¬ IsDomainDefiningFunction (Ioo (-1 : ℝ) 1) univ fun x => (x ^ 2 - 1) ^ 3 := by
  intro h
  refine h.fderiv_ne_zero 1 ?_ ?_
  · rw [frontier_Ioo (by norm_num)]
    exact Or.inr rfl
  · have hd : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ 3) 0 1 := by
      have h1 := (((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).fun_pow 3)
      simpa using h1
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp

end DomainDefiningFunctionSanity

end Published3
