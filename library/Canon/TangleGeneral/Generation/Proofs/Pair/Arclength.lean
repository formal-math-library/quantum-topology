import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.TangleGeneral.Generation.Proofs.TimeDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The change to the length as parameter

A smooth speed bounded below by a positive number is the derivative of a length, counted from a
smooth origin, which is a bijection of the line at each parameter; the time as a function of the
length and the parameter is smooth.  A speed given near a point agrees there with such a speed.

## Main results

* `TangleGeneral.Generation.exists_arclength`: the time as a function of the length.
* `TangleGeneral.Generation.exists_boundedBelow_eventuallyEq`: speeds bounded below.
-/

open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The time as a function of the length.** -/
theorem exists_arclength {ρ : ℝ × P → ℝ} (hρ : ContDiff ℝ ∞ ρ) {m : ℝ} (hm : 0 < m)
    (hle : ∀ q, m ≤ ρ q) {c : P → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∃ θ : ℝ × P → ℝ, ContDiff ℝ ∞ θ ∧ (∀ p, θ (0, p) = c p) ∧
      (∀ q, timeDeriv θ q = (ρ (θ q, q.2))⁻¹) ∧
      (∀ p, StrictMono fun v ↦ θ (v, p)) ∧ ∀ p, Function.Surjective fun v ↦ θ (v, p) := by
  set V : ℝ × P → ℝ := fun q ↦ ∫ t in c q.2..q.1, ρ (t, q.2) with hV
  have hVc : ContDiff ℝ ∞ V := by
    have h₀ : ContDiff ℝ ∞
        fun r : (ℝ × P) × ℝ ↦ ρ (c r.1.2 + (r.1.1 - c r.1.2) * r.2, r.1.2) := by
      have : ContDiff ℝ ∞ fun r : (ℝ × P) × ℝ ↦ c r.1.2 :=
        hc.comp (contDiff_snd.comp contDiff_fst)
      exact hρ.comp ((this.add (((contDiff_fst.comp contDiff_fst).sub this).mul
        contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst))
    have h₁ := contDiff_intervalIntegral_of_contDiff (show ContDiff ℝ ∞ (Function.uncurry
      fun (q : ℝ × P) (x : ℝ) ↦ ρ (c q.2 + (q.1 - c q.2) * x, q.2)) from h₀)
    have e : V = fun q : ℝ × P ↦
        (q.1 - c q.2) • ∫ x in (0 : ℝ)..1, ρ (c q.2 + (q.1 - c q.2) * x, q.2) := by
      funext q
      rw [intervalIntegral.smul_integral_comp_add_mul (f := fun t ↦ ρ (t, q.2))]
      simp [hV]
    rw [e]
    exact (contDiff_fst.sub (hc.comp contDiff_snd)).smul h₁
  have hVd : ∀ τ p, HasDerivAt (fun t ↦ V (t, p)) (ρ (τ, p)) τ := fun τ p ↦
    ((hρ.continuous.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt
      (c p) τ).hasDerivAt
  have hVm : ∀ p, StrictMono fun t ↦ V (t, p) := fun p ↦ strictMono_of_deriv_pos fun t ↦ by
    rw [(hVd t p).deriv]
    exact hm.trans_le (hle _)
  have hgrow : ∀ p, ∀ a b, a ≤ b → m * (b - a) ≤ V (b, p) - V (a, p) := fun p a b hab ↦
    convex_univ.mul_sub_le_image_sub_of_le_deriv (f := fun t ↦ V (t, p))
      (fun t _ ↦ (hVd t p).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hVd t p).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hVd t p).deriv]; exact hle _) a trivial b trivial hab
  have hV₀ : ∀ p, V (c p, p) = 0 := fun p ↦ by simp [hV]
  have hsurj : ∀ p v, ∃ t, V (t, p) = v := fun p v ↦ by
    have hcont : Continuous fun t ↦ V (t, p) :=
      hVc.continuous.comp (continuous_id.prodMk continuous_const)
    have hd : 0 ≤ |v| / m := by positivity
    have h₁ := hgrow p (c p) (c p + |v| / m) (by linarith)
    have h₂ := hgrow p (c p - |v| / m) (c p) (by linarith)
    rw [hV₀, add_sub_cancel_left, mul_div_cancel₀ _ hm.ne'] at h₁
    rw [hV₀, sub_sub_cancel, mul_div_cancel₀ _ hm.ne'] at h₂
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show c p - |v| / m ≤ c p + |v| / m by linarith)
      hcont.continuousOn (⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩ :
        v ∈ Icc (V (c p - |v| / m, p)) (V (c p + |v| / m, p)))
    exact ⟨t, ht⟩
  choose θ hθ using hsurj
  have hinv : ∀ p v t, V (t, p) = v → θ p v = t := fun p v t e ↦
    (hVm p).injective ((hθ p v).trans e.symm)
  have hθc : ContDiff ℝ ∞ fun q : ℝ × P ↦ θ q.2 q.1 := contDiff_iff_contDiffAt.2 fun q ↦ by
    obtain ⟨ψ, ε, δ, hε, -, -, hψ, -, hsol⟩ := ParametricMorse.exists_contDiff_implicit
      (Φ := fun z : (ℝ × P) × ℝ ↦ V (z.2, z.1.2) - z.1.1)
      ((hVc.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).sub
        (contDiff_fst.comp contDiff_fst))
      (p₀ := q) (y₀ := θ q.2 q.1) (sub_eq_zero.2 (hθ q.2 q.1))
      (by rw [((hVd (θ q.2 q.1) q.2).sub_const q.1).deriv]; exact (hm.trans_le (hle _)).ne')
      one_pos
    refine hψ.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds q hε) fun z hz ↦ ?_)
    exact hinv z.2 z.1 (ψ z) (sub_eq_zero.1 (hsol z hz).2.1)
  refine ⟨fun q ↦ θ q.2 q.1, hθc, fun p ↦ hinv p 0 (c p) (hV₀ p), fun q ↦ ?_, fun p ↦ ?_,
    fun p t ↦ ⟨V (t, p), hinv p _ t rfl⟩⟩
  · have h₁ := hasDerivAt_timeDeriv hθc q.1 q.2
    have h₂ := (hVd (θ q.2 q.1) q.2).comp q.1 h₁
    have h₃ : HasDerivAt (fun v ↦ V (θ q.2 v, q.2)) 1 q.1 := by
      simp only [hθ]
      exact hasDerivAt_id' q.1
    exact eq_inv_of_mul_eq_one_right (h₂.unique h₃)
  · exact fun a b hab ↦ (hVm p).lt_iff_lt.1 (by simpa [hθ] using hab)

/-- **A speed given near a point agrees there with one bounded below** by a positive number. -/
theorem exists_boundedBelow_eventuallyEq {ρ : ℝ × P → ℝ} {U : Set (ℝ × P)} (hU : IsOpen U)
    (hρ : ContDiffOn ℝ ∞ ρ U) {q : ℝ × P} (hq : q ∈ U) (h₀ : 0 < ρ q) :
    ∃ (g : ℝ × P → ℝ) (m : ℝ), ContDiff ℝ ∞ g ∧ 0 < m ∧ (∀ z, m ≤ g z) ∧ g =ᶠ[𝓝 q] ρ := by
  obtain ⟨F, hF, hev⟩ := exists_contDiff_eventuallyEq hρ hU hq
  have hFq : ρ q / 2 < F q := by
    rw [hev.self_of_nhds]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hF.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hFq))
  let χ : ContDiffBump q := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z ↦ χ z * F z + (1 - χ z), min (ρ q / 2) 1,
    (χ.contDiff.mul hF).add (contDiff_const.sub χ.contDiff), lt_min (half_pos h₀) one_pos,
    fun z ↦ ?_, ?_⟩
  · by_cases hz : χ z = 0
    · simp [hz]
    have hzball : z ∈ ball q ε := by
      have : z ∈ Function.support χ := hz
      rw [χ.support_eq] at this
      exact ball_subset_ball (show ε / 2 ≤ ε by linarith) this
    have hFz : ρ q / 2 < F z := hball hzball
    nlinarith [χ.nonneg' z, χ.le_one (x := z), min_le_left (ρ q / 2) 1,
      min_le_right (ρ q / 2) 1]
  · filter_upwards [χ.eventuallyEq_one, hev] with z hz hz'
    have e : χ z = 1 := hz
    rw [e, hz']
    ring

end TangleGeneral.Generation
