import Canon.Analysis.Calculus.PlaneCurveCurvature
import Canon.Published2.InflectionPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests of inflection points

* They do not depend on the parametrisation, and constant curves have none.
* For the height in the direction of a vector they are the points where the curvature vector is
  horizontal; in the plane, away from vertical tangents, those where the curvature vanishes.
* The cubic `(t, t ^ 3)` has one at `0`, the parabola `(t, t ^ 2)` has none there.
-/

namespace Published2.IsInflectionPoint.Sanity

open scoped RealInnerProductSpace

open Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constant curve is not regular. -/
theorem not_const (f : E → ℝ) (p : E) (t : ℝ) : ¬ IsInflectionPoint f (fun _ ↦ p) t :=
  fun h ↦ h.1 (deriv_const t p)

/-- An inflection point is one for every regular parametrisation. -/
theorem comp {f : E → ℝ} {γ : ℝ → E} {φ : ℝ → ℝ} {t : ℝ} (hf : Differentiable ℝ f)
    (hγ : Differentiable ℝ γ) (hφ : ContDiff ℝ 1 φ) (h0 : 0 < deriv φ t)
    (h : IsInflectionPoint f γ (φ t)) : IsInflectionPoint f (γ ∘ φ) t := by
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have e : ∀ s, deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) := fun s ↦
    deriv.scomp s (hγ _) (hd s)
  refine ⟨by rw [e]; exact smul_ne_zero h0.ne' h.1, ?_⟩
  have hc : HasDerivAt ((fun s ↦ deriv (f ∘ γ) s / ‖deriv γ s‖) ∘ φ) 0 t := by
    simpa using h.2.comp t (hd t).hasDerivAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(hφ.continuous_deriv le_rfl).continuousAt.eventually (lt_mem_nhds h0)] with s hs
  have e' : deriv (f ∘ γ ∘ φ) s = deriv (f ∘ γ) (φ s) * deriv φ s :=
    deriv_comp (h₂ := f ∘ γ) s ((hf.comp hγ) _) (hd s)
  have hs' : (0 : ℝ) < deriv φ s := hs
  rw [e', e, norm_smul, Real.norm_of_nonneg hs'.le, Function.comp_apply, mul_comm,
    mul_div_mul_left _ _ hs'.ne']

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → E} {t : ℝ}

/-- The derivative of the slope of the height in the direction of `e`. -/
theorem hasDerivAt_slope (e : E) (hγ : ContDiff ℝ 2 γ) (h0 : deriv γ t ≠ 0) :
    HasDerivAt (fun s ↦ deriv ((fun x ↦ ⟪e, x⟫) ∘ γ) s / ‖deriv γ s‖)
      (⟪e, ‖deriv γ t‖ ^ 2 • deriv (deriv γ) t - ⟪deriv γ t, deriv (deriv γ) t⟫ • deriv γ t⟫ /
        ‖deriv γ t‖ ^ 3) t := by
  have hd : Differentiable ℝ γ := hγ.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv γ) := by
    have h : ContDiff ℝ (1 + 1) γ := by simpa [one_add_one_eq_two] using hγ
    exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable one_ne_zero
  have e1 : ∀ s, deriv ((fun x ↦ ⟪e, x⟫) ∘ γ) s = ⟪e, deriv γ s⟫ := fun s ↦ by
    change deriv (fun s ↦ ⟪e, γ s⟫) s = _
    simpa using ((hasDerivAt_const s e).inner ℝ (hd s).hasDerivAt).deriv
  simp only [e1]
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 : HasDerivAt (fun s ↦ ⟪e, deriv γ s⟫) ⟪e, deriv (deriv γ) t⟫ t := by
    simpa using (hasDerivAt_const t e).inner ℝ (hd' t).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ ‖deriv γ s‖)
      (⟪deriv γ t, deriv (deriv γ) t⟫ / ‖deriv γ t‖) t := by
    have h := (hd' t).hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    field_simp
  have h3 := h1.fun_div h2 hn
  have e3 : (⟪e, deriv (deriv γ) t⟫ * ‖deriv γ t‖ -
      ⟪e, deriv γ t⟫ * (⟪deriv γ t, deriv (deriv γ) t⟫ / ‖deriv γ t‖)) / ‖deriv γ t‖ ^ 2 =
      ⟪e, ‖deriv γ t‖ ^ 2 • deriv (deriv γ) t - ⟪deriv γ t, deriv (deriv γ) t⟫ • deriv γ t⟫ /
        ‖deriv γ t‖ ^ 3 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    field_simp
  rwa [e3] at h3

/-- At an inflection point of the height the curvature vector is horizontal. -/
theorem inner_iff (e : E) (hγ : ContDiff ℝ 2 γ) (h0 : deriv γ t ≠ 0) :
    IsInflectionPoint (fun x ↦ ⟪e, x⟫) γ t ↔
      ⟪e, ‖deriv γ t‖ ^ 2 • deriv (deriv γ) t - ⟪deriv γ t, deriv (deriv γ) t⟫ • deriv γ t⟫ =
        0 := by
  have h := hasDerivAt_slope e hγ h0
  have hn : ‖deriv γ t‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 h0)
  refine ⟨fun a ↦ ?_, fun a ↦ ⟨h0, by rwa [a, zero_div] at h⟩⟩
  exact (div_eq_zero_iff.1 (h.unique a.2)).resolve_right hn

/-- In the plane, where the tangent is not vertical, an inflection point of the height is one of
curvature zero. -/
theorem iff_curvature_eq_zero [Fact (finrank ℝ E = 2)] {e : E} (hγ : ContDiff ℝ 2 γ)
    (he : LinearIndependent ℝ ![e, deriv γ t]) :
    IsInflectionPoint (fun x ↦ ⟪e, x⟫) γ t ↔ ParametrizedCurve.curvature γ t = 0 := by
  have h0 : deriv γ t ≠ 0 := he.ne_zero 1
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [inner_iff e hγ h0, ParametrizedCurve.curvature, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 3 hn)]
  generalize deriv (deriv γ) t = a
  generalize deriv γ t = v at *
  have hv : ⟪v, ‖v‖ ^ 2 • a - ⟪v, a⟫ • v⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hw : ‖‖v‖ ^ 2 • a - ⟪v, a⟫ • v‖ ^ 2 = ‖v‖ ^ 2 * (‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v, a⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_smul_left, inner_smul_left, hv,
      inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm v a]
    simp only [conj_trivial]
    ring
  have hc : 0 ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v, a⟫ ^ 2 := by
    have := abs_real_inner_le_norm v a
    rw [sub_nonneg, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [Real.sqrt_eq_zero hc]
  constructor
  · intro h
    have hs : Submodule.span ℝ (Set.range ![e, v]) = ⊤ :=
      he.span_eq_top_of_card_eq_finrank (by simp [Fact.out (p := finrank ℝ E = 2)])
    have hz : ∀ x : E, ⟪x, ‖v‖ ^ 2 • a - ⟪v, a⟫ • v⟫ = 0 := fun x ↦ by
      have hx : x ∈ Submodule.span ℝ (Set.range ![e, v]) := hs ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        exacts [h, hv]
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [inner_self_eq_zero.1 (hz _), norm_zero] at hw
    exact (mul_eq_zero.1 (by simpa using hw.symm)).resolve_left (pow_ne_zero 2 hn)
  · intro h
    rw [h, mul_zero] at hw
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hw), inner_zero_right]

/-- The graph `t ↦ (t, t ^ (n + 2))` in the plane of two orthogonal vectors has an inflection point
at `0` unless it is a parabola. -/
theorem graph_iff {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫ = 0) (n : ℕ) :
    IsInflectionPoint (fun x ↦ ⟪b, x⟫) (fun t ↦ t • a + t ^ (n + 2) • b) 0 ↔ n ≠ 0 := by
  have e : deriv (fun t : ℝ ↦ t • a + t ^ (n + 2) • b) =
      fun t : ℝ ↦ a + ((n + 2) * t ^ (n + 1)) • b := funext fun t ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ t • a + t ^ (n + 2) • b) _ t :=
      ((hasDerivAt_id t).smul_const a).fun_add ((hasDerivAt_pow (n + 2) t).smul_const b)
    exact h.deriv.trans (by simp)
  have e' : deriv (fun t : ℝ ↦ a + ((n + 2) * t ^ (n + 1)) • b) 0 =
      ((n + 2) * ((n + 1) * (0 : ℝ) ^ n)) • b := by
    have h : HasDerivAt (fun t : ℝ ↦ a + ((n + 2) * t ^ (n + 1)) • b) _ 0 :=
      (((hasDerivAt_pow (n + 1) (0 : ℝ)).const_mul (n + 2 : ℝ)).smul_const b).const_add a
    exact h.deriv.trans (by simp)
  have e0 : deriv (fun t : ℝ ↦ t • a + t ^ (n + 2) • b) 0 = a := by rw [e]; simp
  rw [inner_iff b (by fun_prop) (by rwa [e0]), e0, e, e', inner_smul_right, hab, mul_zero,
    zero_smul, sub_zero, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : (n + 2 : ℝ) ≠ 0 := by positivity
  have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp [ha, hb, h1, h2]

end Inner

end Published2.IsInflectionPoint.Sanity
