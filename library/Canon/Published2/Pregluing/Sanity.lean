/-
Tests for `Canon.Published2.Pregluing`.
-/
import Canon.Published2.Pregluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests for splicing and pregluing

* A broken trajectory: the flow of `y₁' = sin y₁`, `y₂' = sin y₂`, the gradient flow of
  `-cos y₁ - cos y₂`, has a trajectory from `(0, 0)` to `(π, 0)` and one from `(π, 0)` to
  `(π, π)`.  Their splice and their pregluing are within `2 exp (-T)` and `2 exp (1 - T)` of a
  true trajectory from `(0, 0)` to `(π, π)`.
* Seen from either end the splice is the trajectory that was moved there, up to a time that goes
  to infinity with `T`; in the middle it is near the common end.
* The pregluing of two solutions of a linear equation solves it up to the derivatives of the
  cutoff functions; it is continuous for continuous data, while the splice of two constants is
  not.
* The splice is the pregluing with the cutoff functions that jump from one to zero and from zero
  to one.
-/

namespace Published2.PregluingSanity

open Published2.Pregluing Filter Topology Real

/-! ### What the splice looks like from its ends and from the middle -/

section Ends

variable {A X : Type*} (u v : A × ℝ → X)

/-- Translated back to the first trajectory, the splice is this trajectory up to the time `T`. -/
theorem splice_sub_eq_of_le {T : ℝ} {p : A × ℝ} (h : p.2 ≤ T) :
    splice (-T) T u v (p.1, p.2 - T) = u p := by
  have : p.2 - T ≤ (-T + T) / 2 := by linarith
  simp [splice, h]

/-- Translated back to the second trajectory, the splice is this trajectory from the time `-T`
on. -/
theorem splice_add_eq_of_lt {T : ℝ} {p : A × ℝ} (h : -T < p.2) :
    splice (-T) T u v (p.1, p.2 + T) = v p := by
  have : ¬ p.2 + T ≤ 0 := by linarith
  simp [splice, this]

/-- At every fixed time the splice comes near the common end of the two trajectories. -/
theorem tendsto_splice [TopologicalSpace X] {x : X} {s : A}
    (hu : Tendsto (fun t => u (s, t)) atTop (𝓝 x)) (hv : Tendsto (fun t => v (s, t)) atBot (𝓝 x))
    (t : ℝ) : Tendsto (fun T => splice (-T) T u v (s, t)) atTop (𝓝 x) := by
  by_cases ht : t ≤ 0
  · simpa [splice, ht, Function.comp_def] using hu.comp (tendsto_atTop_add_const_left _ t tendsto_id)
  · have h : Tendsto (fun T : ℝ => t - T) atTop atBot :=
      tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot
    simpa [splice, ht, Function.comp_def] using hv.comp h

/-- Translating the splice in time translates the two times. -/
theorem splice_add_add (a b c t : ℝ) (s : A) :
    splice (a + c) (b + c) u v (s, t + c) = splice a b u v (s, t) := by
  have h : t + c ≤ (a + c + (b + c)) / 2 ↔ t ≤ (a + b) / 2 := by
    constructor <;> intro h <;> linarith
  simp [splice, h]

end Ends

/-- The splice of two different constants is not continuous. -/
theorem not_continuous_splice :
    ¬ Continuous (splice (-1) 1 (fun _ => 0) fun _ => 1 : Unit × ℝ → ℝ) := by
  intro h
  have h₀ := ((h.comp (Continuous.prodMk_right ())).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₁ : Tendsto (splice (-1) 1 (fun _ => 0) (fun _ => 1) ∘ fun t : ℝ => ((), t)) (𝓝[>] 0)
      (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [splice, not_le.2 (Set.mem_Ioi.1 ht)]
  simpa [splice] using tendsto_nhds_unique h₀ h₁

/-! ### Pregluing -/

section Preglue

variable {A E : Type*}

/-- With the cutoff functions that jump at the middle, pregluing is splicing. -/
theorem preglue_indicator [AddCommGroup E] [Module ℝ E] (a b : ℝ) (ξ η : A × ℝ → E) :
    preglue ((Set.Iic ((a + b) / 2)).indicator 1) ((Set.Ioi ((a + b) / 2)).indicator 1) a b ξ η =
      splice a b ξ η := by
  funext p
  by_cases h : p.2 ≤ (a + b) / 2
  · simp [preglue, splice, h]
  · simp [preglue, splice, h, lt_of_not_ge h]

/-- Pregluing is additive in the pair of sections. -/
theorem preglue_add [AddCommGroup E] [Module ℝ E] (β γ : ℝ → ℝ) (a b : ℝ) (ξ ξ' η η' : A × ℝ → E) :
    preglue β γ a b (ξ + ξ') (η + η') = preglue β γ a b ξ η + preglue β γ a b ξ' η' := by
  funext p
  simp [preglue, smul_add]
  abel

/-- Pregluing continuous sections with continuous cutoff functions gives a continuous section. -/
theorem continuous_preglue [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β γ : ℝ → ℝ} (hβ : Continuous β) (hγ : Continuous γ) {ξ η : A × ℝ → E} (hξ : Continuous ξ)
    (hη : Continuous η) (a b : ℝ) : Continuous (preglue β γ a b ξ η) := by
  unfold preglue
  fun_prop

/-- The pregluing of two solutions of the linear equation `x' = L x` solves this equation up to
an error which is supported where the cutoff functions are not constant. -/
theorem hasDerivAt_preglue [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E)
    {β γ β' γ' : ℝ → ℝ} (hβ : ∀ t, HasDerivAt β (β' t) t) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    {ξ η : Unit × ℝ → E} (hξ : ∀ t, HasDerivAt (fun t => ξ ((), t)) (L (ξ ((), t))) t)
    (hη : ∀ t, HasDerivAt (fun t => η ((), t)) (L (η ((), t))) t) (a b t : ℝ) :
    HasDerivAt (fun t => preglue β γ a b ξ η ((), t))
      (L (preglue β γ a b ξ η ((), t)) + preglue β' γ' a b ξ η ((), t)) t := by
  have h₁ := (hβ t).smul ((hξ (t - a)).comp_sub_const t a)
  have h₂ := (hγ t).smul ((hη (t - b)).comp_sub_const t b)
  refine (h₁.add h₂).congr_deriv ?_
  simp only [preglue, map_add, map_smul]
  abel

end Preglue

/-! ### A broken trajectory -/

/-- The solution of `y' = sin y` that runs from `0` to `π`. -/
noncomputable def kink (t : ℝ) : ℝ := 2 * arctan (exp t)

/-- It solves the equation. -/
theorem hasDerivAt_kink (t : ℝ) : HasDerivAt kink (sin (kink t)) t := by
  have h := ((hasDerivAt_arctan (exp t)).comp t (hasDerivAt_exp t)).const_mul 2
  refine h.congr_deriv ?_
  have hp : 0 < 1 + exp t ^ 2 := by positivity
  unfold kink
  rw [sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [sq_sqrt hp.le]

/-- It is near `0` at early times. -/
theorem abs_kink_le (t : ℝ) : |kink t| ≤ 2 * exp t := by
  have h₀ : 0 < arctan (exp t) := arctan_pos.2 (exp_pos t)
  have h := Real.le_tan h₀.le (arctan_lt_pi_div_two _)
  rw [tan_arctan] at h
  rw [kink, abs_of_pos (by positivity)]
  linarith

/-- It is near `π` at late times. -/
theorem abs_pi_sub_kink_le (t : ℝ) : |π - kink t| ≤ 2 * exp (-t) := by
  have h : π - kink t = kink (-t) := by
    rw [kink, kink, exp_neg, arctan_inv_of_pos (exp_pos t)]
    ring
  rw [h]
  exact abs_kink_le (-t)

/-- The trajectory from `(0, 0)` to `(π, 0)`. -/
noncomputable def first (p : Unit × ℝ) : ℝ × ℝ := (kink p.2, 0)

/-- The trajectory from `(π, 0)` to `(π, π)`. -/
noncomputable def second (p : Unit × ℝ) : ℝ × ℝ := (π, kink p.2)

/-- The trajectory from `(0, 0)` to `(π, π)` that passes near `(π, 0)` from the time `-T` to the
time `T`. -/
noncomputable def trajectory (T : ℝ) (p : Unit × ℝ) : ℝ × ℝ := (kink (p.2 + T), kink (p.2 - T))

/-- The splice of the broken trajectory is near the true one. -/
theorem dist_splice_le (T : ℝ) (p : Unit × ℝ) :
    dist (splice (-T) T first second p) (trajectory T p) ≤ 2 * exp (-T) := by
  rw [Prod.dist_eq, max_le_iff, dist_eq, dist_eq]
  have hT := exp_pos (-T)
  by_cases h : p.2 ≤ 0
  · have h' := abs_kink_le (p.2 - T)
    have := exp_le_exp.2 (show p.2 - T ≤ -T by linarith)
    simp only [splice, first, trajectory, neg_add_cancel, zero_div, h, if_true, sub_neg_eq_add,
      sub_self, abs_zero, zero_sub, abs_neg]
    exact ⟨by linarith, by linarith⟩
  · have h' := abs_pi_sub_kink_le (p.2 + T)
    have := exp_le_exp.2 (show -(p.2 + T) ≤ -T by linarith)
    simp only [splice, second, trajectory, neg_add_cancel, zero_div, h, if_false, sub_self,
      abs_zero]
    exact ⟨by linarith, by linarith⟩

/-- In coordinates centred at `(π, 0)`, the pregluing of the broken trajectory is near the true
one, whatever the cutoff functions do between the times `-1` and `1`. -/
theorem dist_preglue_le {β γ : ℝ → ℝ} (hβ : ∀ t, β t ∈ Set.Icc 0 1) (hγ : ∀ t, γ t ∈ Set.Icc 0 1)
    (hβ₁ : ∀ t ≤ -1, β t = 1) (hγ₁ : ∀ t, 1 ≤ t → γ t = 1) (T : ℝ) (p : Unit × ℝ) :
    dist (preglue β γ (-T) T (fun q => first q - (π, 0)) (fun q => second q - (π, 0)) p)
      (trajectory T p - (π, 0)) ≤ 2 * exp (1 - T) := by
  have hT := exp_pos (1 - T)
  have key : preglue β γ (-T) T (fun q => first q - (π, 0)) (fun q => second q - (π, 0)) p -
      (trajectory T p - (π, 0)) =
        ((1 - β p.2) * (π - kink (p.2 + T)), -((1 - γ p.2) * kink (p.2 - T))) := by
    ext <;> simp [preglue, first, second, trajectory] <;> ring
  rw [dist_eq_norm, key, Prod.norm_def, max_le_iff, norm_neg, norm_mul, norm_mul, norm_eq_abs,
    norm_eq_abs, norm_eq_abs, norm_eq_abs]
  constructor
  · obtain h | h := le_total p.2 (-1)
    · simp [hβ₁ _ h, hT.le]
    · have h₁ := abs_pi_sub_kink_le (p.2 + T)
      have h₂ := exp_le_exp.2 (show -(p.2 + T) ≤ 1 - T by linarith)
      have h₃ : |1 - β p.2| ≤ 1 := abs_le.2 ⟨by linarith [(hβ p.2).2], by linarith [(hβ p.2).1]⟩
      nlinarith [abs_nonneg (π - kink (p.2 + T)), abs_nonneg (1 - β p.2)]
  · obtain h | h := le_total 1 p.2
    · simp [hγ₁ _ h, hT.le]
    · have h₁ := abs_kink_le (p.2 - T)
      have h₂ := exp_le_exp.2 (show p.2 - T ≤ 1 - T by linarith)
      have h₃ : |1 - γ p.2| ≤ 1 := abs_le.2 ⟨by linarith [(hγ p.2).2], by linarith [(hγ p.2).1]⟩
      nlinarith [abs_nonneg (kink (p.2 - T)), abs_nonneg (1 - γ p.2)]

end Published2.PregluingSanity
