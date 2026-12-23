import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.TangleGeneral.Generation.Proofs.Arc.RootCoordinate
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Coordinates along a time

A time along which a coordinate is monotone is recovered from it with its sign: a coordinate
whose square and sign are given is given, the time moves in the direction of the coordinate, and
where a smooth coordinate with derivative not zero is the parameter the time is smooth in it.

## Main results

* `TangleGeneral.Generation.eq_of_sq_eq_of_strictMonoOn`,
  `eq_neg_of_sq_eq_of_strictAntiOn`: the coordinate from its square.
* `TangleGeneral.Generation.nonneg_of_hasDerivAt_of_rightInverse`,
  `nonpos_of_hasDerivAt_of_rightInverse`: the direction of the time.
* `TangleGeneral.Generation.contDiffAt_of_coordinate`: its smoothness.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

/-- The derivative of a function increasing around a time is not negative there. -/
theorem nonneg_of_hasDerivAt_of_eventually {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝[≠] x, 0 ≤ (f y - f x) * (y - x)) : 0 ≤ f' := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf) ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hne
  rw [slope_def_field, show (f y - f x) / (y - x) = (f y - f x) * (y - x) / (y - x) ^ 2 by
    field_simp [sub_ne_zero.2 hne]]
  positivity

/-- The second derivative of an affine image of a function. -/
theorem deriv_deriv_const_mul_sub_const (c e : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun a => c * (f a - e)) x = c * deriv (deriv f) x := by
  rw [show (deriv fun a => c * (f a - e)) = fun a => c * deriv f a from funext fun a => by
    rw [deriv_const_mul_field, deriv_sub_const_fun], deriv_const_mul_field]

variable {f A : ℝ → ℝ} {J : Set ℝ}

/-- A right inverse of an increasing function has a derivative which is not negative. -/
theorem nonneg_of_hasDerivAt_of_rightInverse {A' v : ℝ} (hf : StrictMonoOn f J)
    (hA : HasDerivAt A A' v) (h : ∀ᶠ t in 𝓝 v, A t ∈ J ∧ f (A t) = t) : 0 ≤ A' := by
  refine nonneg_of_hasDerivAt_of_eventually hA ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ⟨ht, e⟩
  obtain ⟨hv, ev⟩ := h.self_of_nhds
  rcases le_total (A t) (A v) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hf.monotoneOn ht hv hle])
  · exact mul_nonneg (by linarith) (by linarith [hf.monotoneOn hv ht hle])

/-- A right inverse of a decreasing function has a derivative which is not positive. -/
theorem nonpos_of_hasDerivAt_of_rightInverse {A' v : ℝ} (hf : StrictAntiOn f J)
    (hA : HasDerivAt A A' v) (h : ∀ᶠ t in 𝓝 v, A t ∈ J ∧ f (A t) = t) : A' ≤ 0 := by
  refine neg_nonneg.1 (nonneg_of_hasDerivAt_of_eventually hA.neg ?_)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ⟨ht, e⟩
  obtain ⟨hv, ev⟩ := h.self_of_nhds
  simp only [Pi.neg_apply]
  rcases le_total (A t) (A v) with hle | hle
  · exact mul_nonneg (by linarith) (by linarith [hf.antitoneOn ht hv hle])
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hf.antitoneOn hv ht hle])

variable {T τ b : ℝ} (hT : T ∈ J) (hτ : T + τ ∈ J) (h₀ : f T = 0)
  (hsq : f (T + τ) ^ 2 = b ^ 2) (hb : (0 < τ → 0 < b) ∧ (τ < 0 → b < 0) ∧ (τ = 0 → b = 0))
include hT hτ h₀ hsq hb

/-- Along an increasing coordinate the coordinate is the root of its square with the sign of the
time. -/
theorem eq_of_sq_eq_of_strictMonoOn (hf : StrictMonoOn f J) : f (T + τ) = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  rcases lt_trichotomy τ 0 with hn | rfl | hn
  · linarith [hf hτ hT (by linarith), hb.2.1 hn]
  · linarith [hb.2.2 rfl]
  · linarith [hf hT hτ (by linarith), hb.1 hn]

/-- Along a decreasing coordinate the coordinate is the root of its square against the sign of
the time. -/
theorem eq_neg_of_sq_eq_of_strictAntiOn (hf : StrictAntiOn f J) : f (T + τ) = -b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  swap
  · exact e
  rcases lt_trichotomy τ 0 with hn | rfl | hn
  · linarith [hf hτ hT (by linarith), hb.2.1 hn]
  · linarith [hb.2.2 rfl]
  · linarith [hf hT hτ (by linarith), hb.1 hn]

omit hT hτ h₀ hsq hb

/-- A time in which a smooth coordinate with derivative not zero is the parameter depends
smoothly on the parameter and moves with it. -/
theorem contDiffAt_of_coordinate {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Φ : ℝ × W → ℝ} {U : Set (ℝ × W)} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) {w₀ : W} (hw₀ : (0, w₀) ∈ U) {d : ℝ}
    (hΦd : HasDerivAt (fun a => Φ (a, w₀)) d 0) (hd : d ≠ 0) {τ : W × ℝ → ℝ}
    (hτ₀ : τ (w₀, 0) = 0) (hτc : ContinuousAt τ (w₀, 0))
    (heq : ∀ᶠ q in 𝓝 (w₀, (0 : ℝ)), Φ (τ q, q.1) = q.2) :
    ContDiffAt ℝ ∞ τ (w₀, 0) ∧ deriv (fun v => τ (w₀, v)) 0 ≠ 0 := by
  let F : ℝ × (W × ℝ) → ℝ := fun p => Φ (p.1, p.2.1) - p.2.2
  let U₂ : Set (ℝ × (W × ℝ)) := (fun p => (p.1, p.2.1)) ⁻¹' U
  have hU₂ : IsOpen U₂ := hU.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hF : ContDiffOn ℝ ∞ F U₂ :=
    (hΦ.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun p hp => hp).sub
      contDiff_snd.snd.contDiffOn
  have hFd : fderiv ℝ F (0, w₀, 0) (1, 0) ≠ 0 := by
    rw [(hasDerivAt_prodMk_const (hF.contDiffAt (hU₂.mem_nhds (x := (0, w₀, 0)) hw₀))).unique
      (hΦd.sub_const (0 : ℝ))]
    exact hd
  have hΦ₀ : Φ (0, w₀) = 0 := by simpa [hτ₀] using heq.self_of_nhds
  obtain ⟨θ, ζ, t, hθ, hζ, ht, -, -, hzero⟩ := exists_smoothZeroGraph hU₂ hF
    (b := (0, w₀, 0)) hw₀ (by simp [F, hΦ₀]) hFd
  have hsmooth : ContDiffAt ℝ ∞ τ (w₀, 0) := by
    refine (ht.contDiffAt (ball_mem_nhds _ hζ)).congr_of_eventuallyEq ?_
    filter_upwards [heq, ball_mem_nhds _ hζ,
      hτc.eventually (show ball (0 : ℝ) θ ∈ 𝓝 (τ (w₀, 0)) by
        rw [hτ₀]; exact ball_mem_nhds _ hθ)] with q hq hqζ hqθ
    exact ((hzero q hqζ _ hqθ).2).1 (by simp [F, hq])
  refine ⟨hsmooth, fun e => zero_ne_one (α := ℝ) ?_⟩
  have hτd : HasDerivAt (fun v => τ (w₀, v)) 0 0 := by
    have := ((hsmooth.comp (f := fun v : ℝ => (w₀, v)) (0 : ℝ)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (τ ∘ fun v : ℝ => (w₀, v)) 0 = 0 from e] at this
  have hid : HasDerivAt (fun v : ℝ => Φ (τ (w₀, v), w₀)) 0 0 := by
    have := hΦd.comp_of_eq (0 : ℝ) hτd hτ₀.symm
    simpa [Function.comp_def] using this
  have hcont : Continuous fun v : ℝ => (w₀, v) := by fun_prop
  exact hid.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
    (hcont.continuousAt.eventually heq))

end TangleGeneral.Generation
