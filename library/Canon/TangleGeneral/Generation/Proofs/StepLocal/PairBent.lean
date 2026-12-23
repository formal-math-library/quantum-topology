import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.TangleGeneral.Generation.Proofs.Pair.Follow
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints

/-!
# Pair members are bent

Every parameter of a pair curve is a change of its unit parameter, whose slope is the derivative
of the height.  So a pair member is bent at all points for one horizontal covector, its one
inflection is at time `0` and it has at most one level point of each sign.

## Main results

* `TangleGeneral.Generation.IsPairCurveIn.exists_comp`: parameters factor through the curve.
* `TangleGeneral.Generation.IsPairMember.bent`: the three properties.
-/

open Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {a b : ∀ i, Fin (K i + 1) → ℝ}

namespace IsPairCurveIn

variable {c : ∀ i, Fin (K i)} {D : Set ℝ} {γ : ℝ → Fin (k + 1) → ℝ}
  (h : IsPairCurveIn a b c D γ)
include h

/-- The curve is smooth at its times. -/
theorem contDiffAt {v : ℝ} (hv : v ∈ D) : ContDiffAt ℝ ∞ γ v :=
  h.smooth.contDiffAt (h.isOpen.mem_nhds hv)

/-- **A parameter of the curve is a change of its time.** -/
theorem exists_comp {p : ℝ → Fin (k + 1) → ℝ} (hp : ContDiffAt ℝ ∞ p 0) (hd : deriv p 0 ≠ 0)
    (hA : ∀ᶠ t in 𝓝 0, p t ∈ γ '' D) {v : ℝ} (hv : v ∈ D) (h0 : p 0 = γ v) :
    ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ α 0 = v ∧ deriv α 0 ≠ 0 ∧ p =ᶠ[𝓝 0] γ ∘ α := by
  obtain ⟨ξ, hξ⟩ := h.forward
  set π : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ ξ ⬝ᵥ fun i ↦ y i.castSucc
  have hπ : ContDiff ℝ ∞ π :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ i.castSucc)
  obtain ⟨g, hg, hge⟩ :=
    exists_contDiff_eventuallyEq (hπ.comp_contDiffOn h.smooth) h.isOpen hv
  have hgd : HasDerivAt g (ξ ⬝ᵥ fun i : Fin k ↦ deriv γ v i.castSucc) v :=
    (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_pi.1 (h.hasDerivAt hv) i.castSucc).const_mul (ξ i)).congr_of_eventuallyEq hge
  obtain ⟨ψ, η, δ, hη, -, -, hψ, hψ₀, hsol⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun z : ℝ × ℝ ↦ g z.2 - z.1) ((hg.comp contDiff_snd).sub contDiff_fst)
    (p₀ := π (γ v)) (y₀ := v) (sub_eq_zero.2 hge.self_of_nhds)
    (by rw [(hgd.sub_const (π (γ v))).deriv]
        simpa only [h.deriv_coord hv] using (hξ v hv).ne') one_pos
  refine ⟨fun t ↦ ψ (π (p t)), hψ.contDiffAt.comp 0 (hπ.contDiffAt.comp 0 hp),
    by simp only [h0, hψ₀], ?_⟩
  have he : p =ᶠ[𝓝 0] γ ∘ fun t ↦ ψ (π (p t)) := by
    have hc : ContinuousAt (fun t ↦ π (p t)) 0 := hπ.continuous.continuousAt.comp hp.continuousAt
    have hc' : ContinuousAt (fun t ↦ ψ (π (p t))) 0 := hψ.continuous.continuousAt.comp hc
    filter_upwards [hA, hc.eventually (show Metric.ball (π (γ v)) η ∈ 𝓝 (π (p 0)) by
        rw [h0]; exact Metric.ball_mem_nhds _ hη),
      hc'.eventually (show {u | u ∈ D ∧ g u = π (γ u)} ∈ 𝓝 (ψ (π (p 0))) by
        rw [h0, hψ₀]
        exact (h.isOpen.eventually_mem hv).and hge)] with t ⟨u, hu, hpu⟩ hb ⟨hw, hgw⟩
    have hsol' : g (ψ (π (p t))) = π (p t) := sub_eq_zero.1 (hsol _ hb).2.1
    change p t = γ (ψ (π (p t)))
    rw [(h.strictMonoOn_forward hξ).injOn hw hu
      (hgw.symm.trans (hsol'.trans (congrArg π hpu.symm)))]
    exact hpu.symm
  refine ⟨fun hd0 ↦ hd ?_, he⟩
  have hα : DifferentiableAt ℝ (fun t ↦ ψ (π (p t))) 0 :=
    (hψ.contDiffAt.comp 0 (hπ.contDiffAt.comp 0 hp)).differentiableAt (by simp)
  refine he.deriv_eq.trans (((h.hasDerivAt hv).scomp_of_eq (0 : ℝ) hα.hasDerivAt
    (by simp [h0, hψ₀])).deriv.trans ?_)
  rw [hd0, zero_smul]

/-- The slope along the unit parameter is the derivative of the height. -/
theorem pathSlope_eventuallyEq {v : ℝ} (hv : v ∈ D) :
    pathSlope γ =ᶠ[𝓝 v] deriv fun u ↦ γ u (Fin.last k) := by
  filter_upwards [h.isOpen.mem_nhds hv] with u hu
  have hone : horizontalCoords (deriv γ u) ⬝ᵥ horizontalCoords (deriv γ u) = 1 := by
    have := h.speed u hu
    simp only [h.deriv_coord hu, sq] at this
    exact this
  rw [pathSlope, vectorSlope, hone, Real.sqrt_one, div_one, h.deriv_coord hu]

/-- The horizontal part of the velocity does not vanish. -/
theorem horizontalCoords_ne_zero {v : ℝ} (hv : v ∈ D) :
    horizontalCoords (deriv γ v) ≠ 0 := fun e ↦ by
  obtain ⟨ξ, hξ⟩ := h.forward
  have := hξ v hv
  simp only [h.deriv_coord hv] at this
  rw [show (fun i : Fin k ↦ deriv γ v i.castSucc) = 0 from e, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- The data of the slope along any parameter. -/
theorem slope_data {p : ℝ → Fin (k + 1) → ℝ} (hp : ContDiffAt ℝ ∞ p 0) (hd : deriv p 0 ≠ 0)
    (hA : ∀ᶠ t in 𝓝 0, p t ∈ γ '' D) {v : ℝ} (hv : v ∈ D) (h0 : p 0 = γ v) :
    ∃ d, d ≠ 0 ∧ deriv p 0 = d • deriv γ v ∧
      pathSlope p 0 = d / |d| * deriv (fun u ↦ γ u (Fin.last k)) v ∧
      deriv (pathSlope p) 0 = |d| * deriv (deriv fun u ↦ γ u (Fin.last k)) v ∧
      (deriv (deriv fun u ↦ γ u (Fin.last k)) v = 0 → deriv (deriv (pathSlope p)) 0 =
        |d| * d * deriv (deriv (deriv fun u ↦ γ u (Fin.last k))) v) := by
  obtain ⟨α, hα, hα0, hα1, he⟩ := h.exists_comp hp hd hA hv h0
  obtain ⟨e₁, e₂, e₃, e₄⟩ :=
    pathSlope_data_of_comp (h.contDiffAt hv) (h.horizontalCoords_ne_zero hv) hα hα0 hα1 he
  have hs := h.pathSlope_eventuallyEq hv
  rw [hs.self_of_nhds] at e₂
  rw [hs.deriv_eq] at e₃ e₄
  rw [hs.deriv.deriv_eq] at e₄
  exact ⟨_, hα1, e₁, e₂, e₃, e₄⟩

/-- The curve itself is a parameter at each time. -/
theorem translate {v : ℝ} (hv : v ∈ D) :
    ContDiffAt ℝ ∞ (fun t ↦ γ (v + t)) 0 ∧ deriv (fun t ↦ γ (v + t)) 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, γ (v + t) ∈ γ '' D := by
  refine ⟨ContDiffAt.comp (g := γ) 0 (by simpa using h.contDiffAt hv)
    (contDiffAt_const.add contDiffAt_id), fun e ↦ ?_, ?_⟩
  · rw [deriv_comp_const_add γ v, add_zero] at e
    exact h.horizontalCoords_ne_zero hv (funext fun i ↦ congrFun e i.castSucc)
  · have hc : Continuous fun t : ℝ ↦ v + t := by fun_prop
    exact (hc.continuousAt.eventually (h.isOpen.mem_nhds (by simpa using hv))).mono
      fun t ht ↦ mem_image_of_mem γ ht

/-- An inflection is at time `0`. -/
theorem eq_zero_of_isInflectionAt {v : ℝ} (hv : v ∈ D) (hi : IsInflectionAt (γ '' D) (γ v)) :
    v = 0 := by
  obtain ⟨hp, hd, hA⟩ := h.translate hv
  obtain ⟨d, hd0, -, -, e, -⟩ := h.slope_data hp hd hA hv (by simp)
  rw [hi _ hp (by simp) hd hA] at e
  have e' := (mul_eq_zero.1 e.symm).resolve_left (abs_ne_zero.2 hd0)
  rcases lt_trichotomy v 0 with hlt | heq | hgt
  · exact absurd e' (h.profile.second_neg v hv hlt).ne
  · exact heq
  · exact absurd e' (h.profile.second_pos v hv hgt).ne'

/-- For each sign one level point. -/
theorem eq_of_isLevelAt {ε : ℝ} (hε : ε ≠ 0) {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D)
    (hlu : IsLevelAt ε (γ '' D) (γ u)) (hlv : IsLevelAt ε (γ '' D) (γ v)) : u = v := by
  have key : ∀ t ∈ D, IsLevelAt ε (γ '' D) (γ t) → deriv (fun u ↦ γ u (Fin.last k)) t = 0 ∧
      0 ≤ ε * deriv (deriv fun u ↦ γ u (Fin.last k)) t := fun t ht hl ↦ by
    obtain ⟨hp, hd, hA⟩ := h.translate ht
    obtain ⟨d, hd0, -, e₂, e₃, -⟩ := h.slope_data hp hd hA ht (by simp)
    obtain ⟨l₁, l₂⟩ := hl _ hp (by simp) hd hA
    rw [e₂] at l₁
    rw [e₃, mul_left_comm] at l₂
    exact ⟨(mul_eq_zero.1 l₁).resolve_left (div_ne_zero hd0 (abs_ne_zero.2 hd0)),
      nonneg_of_mul_nonneg_right l₂ (abs_pos.2 hd0)⟩
  obtain ⟨eu, su⟩ := key u hu hlu
  obtain ⟨ev, sv⟩ := key v hv hlv
  rcases hε.lt_or_gt with he | he
  · exact h.profile.eq_of_deriv_eq_left h.isOpen h.ordConnected hu
      (not_lt.1 fun h' ↦ (mul_neg_of_neg_of_pos he (h.profile.second_pos u hu h')).not_ge su) hv
      (not_lt.1 fun h' ↦ (mul_neg_of_neg_of_pos he (h.profile.second_pos v hv h')).not_ge sv)
      (eu.trans ev.symm)
  · exact h.profile.eq_of_deriv_eq_right h.isOpen h.ordConnected hu
      (not_lt.1 fun h' ↦ (mul_neg_of_pos_of_neg he (h.profile.second_neg u hu h')).not_ge su) hv
      (not_lt.1 fun h' ↦ (mul_neg_of_pos_of_neg he (h.profile.second_neg v hv h')).not_ge sv)
      (eu.trans ev.symm)

end IsPairCurveIn

/-- **A pair member is bent** at all points for one horizontal covector, with at most one
inflection and at most one level point of each sign. -/
theorem IsPairMember.bent {S : Set (Fin (k + 1) → ℝ)}
    {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (hS : IsPairMember a b S w) :
    ∃ ξ : Fin k → ℝ, (∀ y ∈ S, IsBentAt S y (w y) ξ) ∧
      (∀ y ∈ S, ∀ y' ∈ S, IsInflectionAt S y → IsInflectionAt S y' → y = y') ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ y ∈ S, ∀ y' ∈ S, IsLevelAt ε S y → IsLevelAt ε S y' → y = y' := by
  obtain ⟨c, D, γ, h, rfl, hw⟩ := hS
  obtain ⟨ξ, hξ⟩ := h.forward
  refine ⟨ξ, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ p hp h0 hd hA
    obtain ⟨d, hd0, e₁, -, e₃, e₄⟩ := h.slope_data hp hd hA hv h0
    refine ⟨?_, fun hz ↦ ?_⟩
    · rw [e₁, dotProduct_smul, show horizontalCoords (d • deriv γ v) =
        d • horizontalCoords (deriv γ v) from rfl, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        mul_mul_mul_comm]
      refine mul_pos (mul_self_pos.2 hd0) (mul_pos (hw v hv) ?_)
      have := hξ v hv
      simp only [h.deriv_coord hv] at this
      exact this
    · rw [e₃] at hz
      have hz' := (mul_eq_zero.1 hz).resolve_left (abs_ne_zero.2 hd0)
      have hv0 : v = 0 := by
        rcases lt_trichotomy v 0 with hlt | heq | hgt
        · exact absurd hz' (h.profile.second_neg v hv hlt).ne
        · exact heq
        · exact absurd hz' (h.profile.second_pos v hv hgt).ne'
      rw [e₁, e₄ hz', dotProduct_smul, smul_eq_mul, hv0,
        show d * (w (γ 0) ⬝ᵥ deriv γ 0) * (|d| * d * deriv (deriv (deriv fun u ↦
          γ u (Fin.last k))) 0) = d * d * |d| * ((w (γ 0) ⬝ᵥ deriv γ 0) *
            deriv (deriv (deriv fun u ↦ γ u (Fin.last k))) 0) by ring]
      exact mul_pos (mul_pos (mul_self_pos.2 hd0) (abs_pos.2 hd0))
        (mul_pos (hw 0 h.zero_mem) h.profile.third_pos)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hiu hiv
    rw [h.eq_zero_of_isInflectionAt hu hiu, h.eq_zero_of_isInflectionAt hv hiv]
  · rintro ε hε _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hlu hlv
    rw [h.eq_of_isLevelAt hε hu hv hlu hlv]

end TangleGeneral.Generation
