import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingWinding
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Untwisting a bridge loop in the plane

A closed curve in a convex set of the plane that separates `t` from `1/2 - t`, and is immersed
where they agree, is deformed through such curves into a small round circle: it is contracted
towards an interior point, the difference of the two symmetric points is turned to be real, and
the result is joined to the circle linearly.
-/

noncomputable section

open Set Filter Function Complex
open scoped ContDiff Topology Real

namespace Canon.Skein

/-- The plane form of a bridge loop. -/
def IsPlaneBridge (ℓ : ℝ → ℂ) : Prop :=
  (∀ t, Real.cos (2 * π * t) ≠ 0 → ℓ t ≠ ℓ (1 / 2 - t)) ∧
    ∀ t, Real.cos (2 * π * t) = 0 → deriv ℓ t ≠ 0

/-- The cosine of a reflected turn. -/
lemma cos_reflect (t : ℝ) : Real.cos (2 * π * (1 / 2 - t)) = -Real.cos (2 * π * t) := by
  rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.cos_pi_sub]

/-- The sine of a reflected turn. -/
lemma sin_reflect (t : ℝ) : Real.sin (2 * π * (1 / 2 - t)) = Real.sin (2 * π * t) := by
  rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.sin_pi_sub]

/-- The derivative of the cosine of a turn. -/
lemma hasDerivAt_cosTurn (t : ℝ) :
    HasDerivAt (fun u => Real.cos (2 * π * u)) (-(2 * π * Real.sin (2 * π * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  exact h1.cos.congr_deriv (by ring)

/-- The derivative of the sine of a turn. -/
lemma hasDerivAt_sinTurn (t : ℝ) :
    HasDerivAt (fun u => Real.sin (2 * π * u)) (2 * π * Real.cos (2 * π * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  exact h1.sin.congr_deriv (by ring)

/-- The sine is not zero where the cosine is. -/
lemma sinTurn_ne_zero {t : ℝ} (h : Real.cos (2 * π * t) = 0) : Real.sin (2 * π * t) ≠ 0 :=
  fun h' => by simpa [h, h'] using Real.sin_sq_add_cos_sq (2 * π * t)

/-- At a turning point the reflection is a whole number of periods. -/
lemma exists_reflect_eq {t : ℝ} (h : Real.cos (2 * π * t) = 0) :
    ∃ k : ℤ, 1 / 2 - t = t + k := by
  obtain ⟨l, hl⟩ := Real.cos_eq_zero_iff.1 h
  have ht : t = (2 * l + 1) / 4 :=
    mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linear_combination hl)
  exact ⟨-l, by rw [ht]; push_cast; ring⟩

/-- The derivative of a periodic function is periodic. -/
lemma periodic_deriv {f : ℝ → ℂ} (hf : Periodic f 1) : Periodic (deriv f) 1 := fun t => by
  rw [← deriv_comp_add_const f 1 t]
  congr 1
  exact funext hf

/-- A function even about the turning points has derivative zero there. -/
lemma deriv_eq_zero_of_reflect {f : ℝ → ℂ} (hper : Periodic f 1)
    (hev : ∀ t, f (1 / 2 - t) = f t) {t : ℝ} (h : Real.cos (2 * π * t) = 0) : deriv f t = 0 := by
  obtain ⟨k, hk⟩ := exists_reflect_eq h
  have h1 : deriv (fun u => f (1 / 2 - u)) t = -deriv f (1 / 2 - t) := by
    rw [deriv_comp_const_sub]
  rw [show (fun u => f (1 / 2 - u)) = f from funext hev, hk] at h1
  have h2 : deriv f (t + k) = deriv f t := by simpa using (periodic_deriv hper).int_mul k t
  rw [h2] at h1
  exact CharZero.eq_neg_self_iff.1 h1

/-- A product with a function that vanishes at a point has a derivative there as soon as the
other factor is continuous. -/
lemma hasDerivAt_mul_of_eq_zero {c P : ℝ → ℝ} {t c' : ℝ} (hc : HasDerivAt c c' t) (h0 : c t = 0)
    (hP : ContinuousAt P t) : HasDerivAt (fun u => c u * P u) (c' * P t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr (f₁ := fun u => slope c t u * P u) (fun u => ?_)
    ((hasDerivAt_iff_tendsto_slope.1 hc).mul (hP.tendsto.mono_left nhdsWithin_le_nhds))
  simp only [slope_def_field, h0, zero_mul, sub_zero]
  ring

/-- The quotient of an odd difference by the cosine, completed at the turning points. -/
def bridgeQuotient (d : ℝ → ℂ) (t : ℝ) : ℂ :=
  if Real.cos (2 * π * t) = 0 then (-(2 * π * Real.sin (2 * π * t)))⁻¹ • deriv d t
  else (Real.cos (2 * π * t))⁻¹ • d t

/-- The quotient of a bridge is continuous. -/
lemma continuous_bridgeQuotient {d : ℝ → ℂ} (hd : Differentiable ℝ d)
    (h0 : ∀ t, Real.cos (2 * π * t) = 0 → d t = 0) : Continuous (bridgeQuotient d) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases hc : Real.cos (2 * π * t) = 0
  swap
  · have hev : ∀ᶠ u in 𝓝 t, bridgeQuotient d u = (Real.cos (2 * π * u))⁻¹ • d u := by
      filter_upwards [(hasDerivAt_cosTurn t).continuousAt.eventually_ne hc] with u hu
      exact if_neg hu
    exact (((hasDerivAt_cosTurn t).continuousAt.inv₀ hc).smul
      (hd t).continuousAt).congr (hev.mono fun u h => h.symm)
  rw [ContinuousAt, bridgeQuotient, if_pos hc, ← nhdsNE_sup_pure, tendsto_sup]
  refine ⟨?_, by
    have := tendsto_pure_nhds (bridgeQuotient d) t
    rwa [bridgeQuotient, if_pos hc] at this⟩
  have hne : -(2 * π * Real.sin (2 * π * t)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (by positivity) (sinTurn_ne_zero hc))
  have h1 := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_cosTurn t)
  have h2 := hasDerivAt_iff_tendsto_slope.1 (hd t).hasDerivAt
  refine ((h1.inv₀ hne).smul h2).congr' ?_
  filter_upwards [h1.eventually_ne hne, self_mem_nhdsWithin] with u hu hne'
  rw [slope_def_field, hc, sub_zero] at hu
  have hcu : Real.cos (2 * π * u) ≠ 0 := fun h => hu (by rw [h, zero_div])
  rw [bridgeQuotient, if_neg hcu, slope_def_field, slope_def_module, hc, sub_zero, h0 t hc,
    sub_zero, smul_smul]
  congr 1
  field_simp [sub_ne_zero.2 hne']

/-- **Untwisting.** A property of curves that is carried along families of bridge loops in `T`
passes from a bridge loop to a round circle about any inner point. -/
theorem exists_circle_of_planeBridge {T : Set ℂ} (hT : Convex ℝ T) {e₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall e₀ ρ ⊆ T) {P : (ℝ → ℂ) → Prop}
    (hP : ∀ G : ℝ × ℝ → ℂ, ContDiff ℝ ∞ G → (∀ r, Periodic (fun t => G (r, t)) 1) →
      (∀ q, G q ∈ T) → (∀ r, IsPlaneBridge fun t => G (r, t)) →
      P (fun t => G (0, t)) → P fun t => G (1, t))
    {ℓ : ℝ → ℂ} (hℓ : ContDiff ℝ ∞ ℓ) (hper : Periodic ℓ 1) (hℓT : ∀ t, ℓ t ∈ T)
    (hbr : IsPlaneBridge ℓ) (h : P ℓ) :
    P fun t => e₀ + (ρ / 4 : ℝ) • ((Real.cos (2 * π * t) : ℂ) + Real.sin (2 * π * t) * I) := by
  set χ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ q.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have hχI : ∀ r, χ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  obtain ⟨C, hC⟩ := hper.compact_of_continuous one_ne_zero hℓ.continuous
    |>.isBounded.subset_closedBall e₀
  set K := max C 1
  have hK : ∀ t, ‖ℓ t - e₀‖ ≤ K := fun t => by
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.1 (hC (mem_range_self t))).trans (le_max_left _ _)
  have hK1 : 1 ≤ K := le_max_right _ _
  set ε := min (ρ / (8 * K)) 1
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hεK : ε * K ≤ ρ / 8 := by
    calc ε * K ≤ ρ / (8 * K) * K :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ = ρ / 8 := by field_simp
  -- contraction towards the inner point
  let μ : ℝ → ℝ := fun r => 1 - χ r * (1 - ε)
  have hμ : ∀ r, μ r ∈ Icc ε 1 := fun r => by
    obtain ⟨h1, h2⟩ := hχI r
    constructor <;> simp only [μ] <;> nlinarith [min_le_right (ρ / (8 * K)) 1]
  let G₁ : ℝ × ℝ → ℂ := fun q => e₀ + μ q.1 • (ℓ q.2 - e₀)
  have hG₁ : ∀ r, IsPlaneBridge fun t => G₁ (r, t) := fun r => by
    have hne : μ r ≠ 0 := (hε.trans_le (hμ r).1).ne'
    refine ⟨fun t ht heq => hbr.1 t ht ?_, fun t ht => ?_⟩
    · simpa [G₁, hne] using heq
    · have hd : HasDerivAt (fun t => G₁ (r, t)) (μ r • deriv ℓ t) t :=
        (((hℓ.differentiable (by simp) t).hasDerivAt.sub_const e₀).const_smul (μ r)).const_add e₀
      rw [hd.deriv]
      exact smul_ne_zero hne (hbr.2 t ht)
  have h₁ : P fun t => G₁ (1, t) := by
    refine hP G₁ (contDiff_const.add ((contDiff_const.sub (hχ.mul contDiff_const)).smul
      ((hℓ.comp contDiff_snd).sub contDiff_const))) (fun r t => ?_) (fun q => ?_) hG₁ ?_
    · show G₁ (r, t + 1) = G₁ (r, t)
      simp only [G₁, hper t]
    · exact hT.add_smul_sub_mem (hball (Metric.mem_closedBall_self hρ.le)) (hℓT q.2)
        ⟨hε.le.trans (hμ q.1).1, (hμ q.1).2⟩
    · simpa [G₁, μ, χ, Real.smoothTransition.zero] using h
  set ℓ₁ : ℝ → ℂ := fun t => G₁ (1, t) with hℓ₁def
  have hℓ₁ : ContDiff ℝ ∞ ℓ₁ :=
    contDiff_const.add ((hℓ.sub (contDiff_const (c := e₀))).const_smul (μ 1))
  have hper₁ : Periodic ℓ₁ 1 := fun t => by simp only [hℓ₁def, G₁, hper t]
  have hbd : ∀ t, ‖ℓ₁ t - e₀‖ ≤ ρ / 8 := fun t => by
    simp only [hℓ₁def, G₁, μ, χ, Real.smoothTransition.one, one_mul, sub_sub_cancel,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hK t) hε.le).trans hεK
  have hbr₁ : IsPlaneBridge ℓ₁ := hG₁ 1
  -- the even and odd parts
  let mid : ℝ → ℂ := fun t => (1 / 2 : ℝ) • (ℓ₁ t + ℓ₁ (1 / 2 - t))
  let d : ℝ → ℂ := fun t => (1 / 2 : ℝ) • (ℓ₁ t - ℓ₁ (1 / 2 - t))
  have hrefl : ContDiff ℝ ∞ fun t : ℝ => ℓ₁ (1 / 2 - t) :=
    hℓ₁.comp (contDiff_const.sub contDiff_id)
  have hmid : ContDiff ℝ ∞ mid := (hℓ₁.add hrefl).const_smul _
  have hdc : ContDiff ℝ ∞ d := (hℓ₁.sub hrefl).const_smul _
  have hperR : ∀ t, ℓ₁ (1 / 2 - (t + 1)) = ℓ₁ (1 / 2 - t) := fun t => by
    rw [show 1 / 2 - (t + 1) = 1 / 2 - t - 1 by ring]; exact hper₁.sub_eq _
  have hmidp : Periodic mid 1 := fun t => by simp only [mid, hper₁ t, hperR t]
  have hdp : Periodic d 1 := fun t => by simp only [d, hper₁ t, hperR t]
  have hmidev : ∀ t, mid (1 / 2 - t) = mid t := fun t => by
    simp only [mid, sub_sub_cancel]; rw [add_comm]
  have hdodd : ∀ t, d (1 / 2 - t) = -d t := fun t => by
    simp only [d, sub_sub_cancel, ← smul_neg, neg_sub]
  have hd0 : ∀ t, Real.cos (2 * π * t) = 0 → d t = 0 := fun t ht => by
    obtain ⟨k, hk⟩ := exists_reflect_eq ht
    simp only [d, hk]
    rw [show ℓ₁ (t + k) = ℓ₁ t by simpa using hper₁.int_mul k t, sub_self, smul_zero]
  have hsum : ∀ t, ℓ₁ t = mid t + d t := fun t => by simp only [mid, d]; module
  have hdne : ∀ t, Real.cos (2 * π * t) ≠ 0 → d t ≠ 0 := fun t ht h0 => hbr₁.1 t ht
    (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (by norm_num)))
  have hd' : ∀ t, Real.cos (2 * π * t) = 0 → deriv d t ≠ 0 := fun t ht h0 => hbr₁.2 t ht (by
    rw [funext hsum,
        deriv_fun_add (hmid.differentiable (by simp) t) (hdc.differentiable (by simp) t),
      deriv_eq_zero_of_reflect hmidp hmidev ht, h0, add_zero])
  -- the direction of the odd part
  set e := bridgeQuotient d with he
  have hec : Continuous e := continuous_bridgeQuotient (hdc.differentiable (by simp)) hd0
  have hep : Periodic e 1 := fun t => by
    simp only [he, bridgeQuotient, hdp t, periodic_deriv hdp t,
      show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hene : ∀ t, e t ≠ 0 := fun t => by
    simp only [he, bridgeQuotient]
    split_ifs with hc
    · exact smul_ne_zero (inv_ne_zero (neg_ne_zero.2
        (mul_ne_zero (by positivity) (sinTurn_ne_zero hc)))) (hd' t hc)
    · exact smul_ne_zero (inv_ne_zero hc) (hdne t hc)
  have heev : ∀ t, e (1 / 2 - t) = e t := fun t => by
    have hderiv : deriv d (1 / 2 - t) = deriv d t := by
      have h1 : deriv (fun u => d (1 / 2 - u)) t = -deriv d (1 / 2 - t) := deriv_comp_const_sub ..
      rw [show (fun u => d (1 / 2 - u)) = fun u => -d u from funext hdodd, deriv.fun_neg] at h1
      exact (neg_injective h1).symm
    simp only [he, bridgeQuotient, cos_reflect, sin_reflect, hderiv, neg_eq_zero, hdodd, inv_neg,
      neg_smul, smul_neg, neg_neg]
  obtain ⟨n, θ, ⟨hθ, hθp⟩, hpos⟩ := exists_isAngle (β := fun t => (e t).re) (γ := fun t => (e t).im)
    (continuous_re.comp hec) (continuous_im.comp hec) (fun t => congrArg Complex.re (hep t))
    (fun t => congrArg Complex.im (hep t)) fun t => by
      by_contra hh
      rw [not_or, not_not, not_not] at hh
      exact hene t (Complex.ext hh.1 hh.2)
  let ψ : ℝ → ℝ := fun t => (θ t + θ (1 / 2 - t)) / 2
  have hψc : ContDiff ℝ ∞ ψ := (hθ.add (hθ.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hψp : Periodic ψ 1 := fun t => by
    have h2 := hθp (1 / 2 - t - 1)
    rw [sub_add_cancel] at h2
    simp only [ψ, hθp t, show 1 / 2 - (t + 1) = 1 / 2 - t - 1 by ring, h2]
    ring
  have hψev : ∀ t, ψ (1 / 2 - t) = ψ t := fun t => by simp only [ψ, sub_sub_cancel]; ring
  -- the two angles at one height differ by less than a half turn
  have hpos' : ∀ t, 0 < (e t).re * Real.cos (θ (1 / 2 - t)) + (e t).im * Real.sin (θ (1 / 2 - t)) :=
    fun t => by
      have := hpos (1 / 2 - t)
      rwa [heev] at this
  let D : ℝ → ℝ := fun t => θ t - θ (1 / 2 - t)
  have hDc : Continuous D := hθ.continuous.sub
      (hθ.continuous.comp (continuous_const.sub continuous_id))
  have hDne : ∀ t, D t ≠ π ∧ D t ≠ -π := fun t => by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;>
    · have e1 : θ (1 / 2 - t) = θ t - D t := by simp [D]
      have h1 := hpos' t
      rw [e1, h0] at h1
      first
      | (rw [Real.cos_sub_pi, Real.sin_sub_pi] at h1; linarith [hpos t])
      | (rw [sub_neg_eq_add, Real.cos_add_pi, Real.sin_add_pi] at h1; linarith [hpos t])
  have hD : ∀ t, |D t| < π := fun t => by
    have h0 : D (1 / 4) = 0 := by norm_num [D]
    refine abs_lt.2 ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (1 / 4))
        hDc.continuousOn ⟨hle, by rw [h0]; linarith [Real.pi_pos]⟩
      exact (hDne u).2 hu
    · obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 / 4)) (mem_univ t)
        hDc.continuousOn ⟨by rw [h0]; exact Real.pi_pos.le, hle⟩
      exact (hDne u).1 hu
  let Q : ℝ → ℝ := fun t => (e t).re * Real.cos (ψ t) + (e t).im * Real.sin (ψ t)
  have hQc : Continuous Q :=
    ((continuous_re.comp hec).mul (Real.continuous_cos.comp hψc.continuous)).add
      ((continuous_im.comp hec).mul (Real.continuous_sin.comp hψc.continuous))
  have hQ : ∀ t, 0 < Q t := fun t => by
    have hc : 0 < Real.cos (D t / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.1 (hD t)).1], by linarith [(abs_lt.1 (hD t)).2]⟩
    have hadd := add_pos (hpos t) (hpos' t)
    have e1 : θ t = ψ t + D t / 2 := by simp only [ψ, D]; ring
    have e2 : θ (1 / 2 - t) = ψ t - D t / 2 := by simp only [ψ, D]; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] at hadd
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hle)]
  -- turning the odd part
  let rot : ℝ → ℝ → ℂ := fun r t => exp (-(χ r * ψ t : ℝ) * I)
  have hrot : ContDiff ℝ ∞ fun q : ℝ × ℝ => rot q.1 q.2 :=
    (((Complex.ofRealCLM.contDiff.comp (hχ.mul (hψc.comp contDiff_snd))).neg).mul
      contDiff_const).cexp
  have hrot_norm : ∀ r t, ‖rot r t‖ = 1 := fun r t => by
    simp only [rot]
    rw [← Complex.ofReal_neg, norm_exp_ofReal_mul_I]
  let G₂ : ℝ × ℝ → ℂ := fun q => mid q.2 + rot q.1 q.2 * d q.2
  have hrotp : ∀ r t, rot r (t + 1) = rot r t := fun r t => by simp only [rot, hψp t]
  have hrotev : ∀ r t, rot r (1 / 2 - t) = rot r t := fun r t => by simp only [rot, hψev t]
  have hG₂d : ∀ r t, Real.cos (2 * π * t) = 0 →
      HasDerivAt (fun u => G₂ (r, u)) (rot r t * deriv d t) t := fun r t ht => by
    have hm : HasDerivAt mid 0 t := by
      have := (hmid.differentiable (by simp) t).hasDerivAt
      rwa [deriv_eq_zero_of_reflect hmidp hmidev ht] at this
    have hr : DifferentiableAt ℝ (fun u => rot r u) t :=
      ((hrot.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
    have := hm.add (hr.hasDerivAt.mul (hdc.differentiable (by simp) t).hasDerivAt)
    rw [hd0 t ht, mul_zero, zero_add, zero_add] at this
    exact this
  have hmidb : ∀ t, ‖mid t - e₀‖ ≤ ρ / 8 ∧ ‖d t‖ ≤ ρ / 8 := fun t => by
    constructor
    · rw [show mid t - e₀ = (1 / 2 : ℝ) • ((ℓ₁ t - e₀) + (ℓ₁ (1 / 2 - t) - e₀)) by
        simp only [mid]; module, norm_smul]
      calc ‖(1 / 2 : ℝ)‖ * _ ≤ ‖(1 / 2 : ℝ)‖ * (ρ / 8 + ρ / 8) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add (hbd _) (hbd _))
        _ = ρ / 8 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; ring
    · rw [show d t = (1 / 2 : ℝ) • ((ℓ₁ t - e₀) - (ℓ₁ (1 / 2 - t) - e₀)) by
        simp only [d]; module, norm_smul]
      calc ‖(1 / 2 : ℝ)‖ * _ ≤ ‖(1 / 2 : ℝ)‖ * (ρ / 8 + ρ / 8) := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add (hbd _) (hbd _))
        _ = ρ / 8 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; ring
  have hG₂T : ∀ q, G₂ q ∈ Metric.closedBall e₀ ρ := fun q => by
    rw [Metric.mem_closedBall, dist_eq_norm, show G₂ q - e₀ = (mid q.2 - e₀) + rot q.1 q.2 * d q.2
      by simp only [G₂]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hrot_norm, one_mul]
    linarith [(hmidb q.2).1, (hmidb q.2).2]
  have h₂ : P fun t => G₂ (1, t) := by
    refine hP G₂ ((hmid.comp contDiff_snd).add (hrot.mul (hdc.comp contDiff_snd)))
      (fun r t => ?_) (fun q => hball (hG₂T q)) (fun r => ⟨fun t ht heq => ?_, fun t ht => ?_⟩) ?_
    · show G₂ (r, t + 1) = G₂ (r, t)
      simp only [G₂, hmidp t, hdp t, hrotp r t]
    · simp only [G₂, hmidev t, hdodd t, hrotev r t, mul_neg, add_right_inj] at heq
      exact mul_ne_zero (exp_ne_zero _) (hdne t ht) (CharZero.eq_neg_self_iff.1 heq)
    · rw [(hG₂d r t ht).deriv]
      exact mul_ne_zero (exp_ne_zero _) (hd' t ht)
    · convert h₁ using 1
      funext t
      simp only [G₂, rot, χ, Real.smoothTransition.zero, zero_mul, Complex.ofReal_zero, neg_zero,
        exp_zero, one_mul]
      exact (hsum t).symm
  set ℓ₂ : ℝ → ℂ := fun t => G₂ (1, t) with hℓ₂def
  set circ : ℝ → ℂ := fun t =>
    e₀ + (ρ / 4 : ℝ) • ((Real.cos (2 * π * t) : ℂ) + Real.sin (2 * π * t) * I) with hcirc
  have hd_re : ∀ t, (rot 1 t * d t).re = Real.cos (2 * π * t) * Q t := fun t => by
    have hrot1 : rot 1 t = exp (((-ψ t : ℝ) : ℂ) * I) := by
      simp only [rot, χ, Real.smoothTransition.one, one_mul, Complex.ofReal_neg]
    have hd_eq : d t = Real.cos (2 * π * t) • e t := by
      simp only [he, bridgeQuotient]
      split_ifs with hc
      · rw [hd0 t hc, hc, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hrot1, hd_eq, Complex.mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg, Complex.smul_re, Complex.smul_im]
    simp only [Q, smul_eq_mul]
    ring
  let G₃ : ℝ × ℝ → ℂ := fun q => (1 - χ q.1) • ℓ₂ q.2 + χ q.1 • circ q.2
  have hℓ₂ : ContDiff ℝ ∞ ℓ₂ :=
    hmid.add ((hrot.comp (contDiff_const.prodMk contDiff_id)).mul hdc)
  have hcircC : ContDiff ℝ ∞ circ := by
    have : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := by fun_prop
    exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp this.cos).add
      ((Complex.ofRealCLM.contDiff.comp this.sin).mul contDiff_const)).const_smul _)
  have hcircT : ∀ t, circ t ∈ Metric.closedBall e₀ ρ := fun t => by
    rw [Metric.mem_closedBall, dist_eq_norm, hcirc]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), show (Real.cos (2 * π * t) : ℂ) + Real.sin (2 * π * t) * I =
      exp ((2 * π * t : ℝ) * I) by rw [exp_mul_I, ofReal_cos, ofReal_sin], norm_exp_ofReal_mul_I]
    linarith
  have hℓ₂p : Periodic ℓ₂ 1 := fun t => by simp only [hℓ₂def, G₂, hmidp t, hdp t, hrotp 1 t]
  have hcircp : Periodic circ 1 := fun t => by
    simp only [hcirc, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have hre : ∀ r t, (G₃ (r, t) - G₃ (r, 1 / 2 - t)).re =
      2 * (Real.cos (2 * π * t) * ((1 - χ r) * Q t + χ r * (ρ / 4))) := fun r t => by
    have h1 : (ℓ₂ t - ℓ₂ (1 / 2 - t)).re = 2 * (Real.cos (2 * π * t) * Q t) := by
      rw [show ℓ₂ t - ℓ₂ (1 / 2 - t) = rot 1 t * d t + rot 1 t * d t by
        simp only [hℓ₂def, G₂, hmidev t, hdodd t, hrotev 1 t]; ring, Complex.add_re, hd_re t]
      ring
    have h2 : (circ t - circ (1 / 2 - t)).re = 2 * (Real.cos (2 * π * t) * (ρ / 4)) := by
      simp only [hcirc, cos_reflect, sin_reflect, Complex.sub_re, Complex.add_re, Complex.smul_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        smul_eq_mul]
      ring
    rw [show G₃ (r, t) - G₃ (r, 1 / 2 - t) = (1 - χ r) • (ℓ₂ t - ℓ₂ (1 / 2 - t)) +
      χ r • (circ t - circ (1 / 2 - t)) by simp only [G₃]; module, Complex.add_re,
      Complex.smul_re, Complex.smul_re, h1, h2, smul_eq_mul, smul_eq_mul]
    ring
  have hcoef : ∀ r t, 0 < (1 - χ r) * Q t + χ r * (ρ / 4) := fun r t => by
    obtain ⟨a, b⟩ := hχI r
    rcases b.eq_or_lt with e' | e'
    · rw [e']; linarith
    · nlinarith [mul_pos (sub_pos.2 e') (hQ t), mul_nonneg a (by linarith : (0:ℝ) ≤ ρ / 4)]
  have h₃ : P fun t => G₃ (1, t) := by
    refine hP G₃ (((contDiff_const.sub hχ).smul (hℓ₂.comp contDiff_snd)).add
      (hχ.smul (hcircC.comp contDiff_snd))) (fun r t => ?_)
      (fun q => hball ((convex_closedBall e₀ ρ) (hG₂T _) (hcircT _) (sub_nonneg.2 (hχI q.1).2)
        (hχI q.1).1 (sub_add_cancel _ _)))
      (fun r => ⟨fun t ht heq => ?_, fun t ht => ?_⟩) ?_
    · show G₃ (r, t + 1) = G₃ (r, t)
      simp only [G₃, hℓ₂p t, hcircp t]
    · have h' := hre r t
      rw [sub_eq_zero.2 heq, Complex.zero_re] at h'
      exact mul_ne_zero two_ne_zero (mul_ne_zero ht (hcoef r t).ne') h'.symm
    · have h1 : HasDerivAt (fun u => (ℓ₂ u).re)
          (-(2 * π * Real.sin (2 * π * t)) * Q t) t := by
        have hm : HasDerivAt (fun u => (mid u).re) 0 t := by
          have := (hmid.differentiable (by simp) t).hasDerivAt
          rw [deriv_eq_zero_of_reflect hmidp hmidev ht] at this
          exact ((Complex.reCLM.hasFDerivAt (x := mid t)).comp_hasDerivAt t this).congr_deriv
            (_root_.map_zero _)
        have := hm.add (hasDerivAt_mul_of_eq_zero (hasDerivAt_cosTurn t) ht hQc.continuousAt)
        rw [zero_add] at this
        refine this.congr_of_eventuallyEq (.of_forall fun u => ?_)
        simp only [hℓ₂def, G₂, Complex.add_re, hd_re u, Pi.add_apply]
      have h2 : HasDerivAt (fun u => (circ u).re)
          (ρ / 4 * -(2 * π * Real.sin (2 * π * t))) t := by
        refine (((hasDerivAt_cosTurn t).const_mul (ρ / 4)).const_add e₀.re).congr_of_eventuallyEq
          (.of_forall fun u => ?_)
        simp only [hcirc, Complex.add_re, Complex.smul_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, smul_eq_mul]
        ring
      have h3 : HasDerivAt (fun u => (G₃ (r, u)).re) ((1 - χ r) *
          (-(2 * π * Real.sin (2 * π * t)) * Q t) +
            χ r * (ρ / 4 * -(2 * π * Real.sin (2 * π * t)))) t := by
        refine ((h1.const_mul (1 - χ r)).add (h2.const_mul (χ r))).congr_of_eventuallyEq
          (.of_forall fun u => ?_)
        simp [G₃]
      have hdiff : DifferentiableAt ℝ (fun u => G₃ (r, u)) t :=
        ((hℓ₂.const_smul (1 - χ r)).add (hcircC.const_smul (χ r))).differentiable (by simp) t
      intro h0
      have := h3.unique (((Complex.reCLM.hasFDerivAt (x := G₃ (r, t))).comp_hasDerivAt t
          hdiff.hasDerivAt).congr_deriv (h0.symm ▸ _root_.map_zero Complex.reCLM))
      refine mul_ne_zero (mul_ne_zero (by positivity : (2 * π : ℝ) ≠ 0) (sinTurn_ne_zero ht))
        (hcoef r t).ne' ?_
      linarith
    · simpa [G₃, χ, Real.smoothTransition.zero] using h₂
  convert h₃ using 1
  funext t
  simp [G₃, χ, Real.smoothTransition.one, hcirc]

end Canon.Skein
