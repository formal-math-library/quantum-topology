import Canon.TangleGeneral.Generation.Proofs.StepLocal.Isolated
import Canon.TangleGeneral.Generation.Proofs.StepLocal.StableExtrema
import Canon.TangleGeneral.Smoothing.Proofs.FramedCondition

/-!
# Points with framed height are isolated among the horizontal ones and at their height

At a point with framed height of a member of curves without heights one of the first three
derivatives of the height along the member does not vanish.  So near it no other point of the
member is horizontal and none has the same height.

## Main results

* `TangleGeneral.Generation.eventually_deriv_ne_zero`: derivatives near such a point.
* `TangleGeneral.Generation.exists_smoothMemberCurve`: a smooth parameter of a member.
* `TangleGeneral.Generation.eventually_eq_of_isFramedAt`: the isolation.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

/-- The derivative of a smooth function is smooth. -/
theorem contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (fderiv_apply_one_eq_deriv (f := f) (x := t)).symm)

/-- Next to a point at which a derivative of order at most three does not vanish, the first
derivative does not. -/
theorem eventually_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h : deriv f 0 ≠ 0 ∨ iteratedDeriv 2 f 0 ≠ 0 ∨ iteratedDeriv 3 f 0 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv f t ≠ 0 := by
  by_cases h0 : deriv f 0 = 0
  · have hd : ContDiffAt ℝ ∞ (deriv f) 0 := contDiffAt_deriv hf
    refine (eventually_ne_of_iteratedDeriv hd ?_).mono fun t ht ↦ h0 ▸ ht
    rcases h with h | h | h
    · exact absurd h0 h
    · exact Or.inl (by rwa [iteratedDeriv_succ', iteratedDeriv_one] at h)
    · exact Or.inr (Or.inl (by rwa [iteratedDeriv_succ'] at h))
  · exact ((contDiffAt_deriv hf).continuousAt.eventually_ne h0).filter_mono
      nhdsWithin_le_nhds

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → FamilyMember (k + 1) 1 K}

/-- **A smooth parameter of a member** without heights near one of its points, which runs through
the points nearby and where a moving height leaves no horizontal point. -/
theorem exists_smoothMemberCurve (hv : IsMemberFamily 1 v)
    (h0 : ∀ s, ∀ y ∈ (v s).part 0, y.1 = 0) {s : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v s).part 0) :
    ∃ (c : ℝ → Fin (k + 1) → ℝ) (τ : Canon.Bordism.Ambient (k + 1) → ℝ),
      ContDiffAt ℝ ∞ c 0 ∧ c 0 = e.2 ∧ deriv c 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, ((0, c t) : Canon.Bordism.Ambient (k + 1)) ∈ (v s).part 0 ∧
        (deriv (fun r ↦ c r (Fin.last k)) t ≠ 0 → ¬ IsHorizontalIn (v s) (0, c t))) ∧
      ContinuousAt τ e ∧ τ e = 0 ∧ ∀ᶠ y in 𝓝 e, y ∈ (v s).part 0 → (0, c (τ y)) = y := by
  have hS := isFibrewiseSubmanifold_memberTimes hv h0
  have hin : ∀ y, y ∈ (v s).part 0 → (y.2, s) ∈ memberTimes v := fun y hy ↦ by
    change ((0 : ℕ → ℝ), y.2) ∈ (v s).part 0
    rwa [← h0 s y hy]
  have hp : (e.2, s) ∈ memberTimes v := hin e he
  let T := Submodule.span ℝ (tangentConeAt ℝ {a | (a, s) ∈ memberTimes v} e.2)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin (k + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hS.exists_graph hp rfl π fun y ↦ DFunLike.congr_fun hπ₀ y
  have hfin := hS.finrank_span_tangentConeAt hp
  obtain ⟨d, hd0, hd⟩ := finrank_eq_one_iff'.1 hfin
  choose φ hφ using hd
  let φL : T →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := φ
      map_add' := fun y z ↦ smul_left_injective ℝ hd0 <| by simp [add_smul, hφ]
      map_smul' := fun a y ↦ smul_left_injective ℝ hd0 <| by simp [mul_smul, hφ] }
  let c : ℝ → Fin (k + 1) → ℝ := fun t ↦ sec (π e.2 + t • d, s)
  have hl : ContDiff ℝ ∞ fun t : ℝ ↦ π e.2 + t • d := by fun_prop
  have hcc : ∀ t, (π e.2 + t • d, s) ∈ O → ContDiffAt ℝ ∞ c t := fun t ht ↦
    ContDiffAt.comp (g := fun a ↦ sec (a, s)) t (hsec.1 _ ht) hl.contDiffAt
  have hO0 : (π e.2 + (0 : ℝ) • d, s) ∈ O := by
    simpa using (huniq (e.2, s) hpW (hin e he)).1
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (π e.2 + t • d, s) ∈ O :=
    (hl.continuous.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds hO0)
  have hne : ∀ t, (π e.2 + t • d, s) ∈ O → deriv c t ≠ 0 := fun t ht h ↦ hd0 <| by
    have h₁ := π.hasFDerivAt.comp_hasDerivAt t
      ((hcc t ht).differentiableAt (by simp)).hasDerivAt
    rw [h, map_zero] at h₁
    have h₂ : HasDerivAt (fun t : ℝ ↦ π e.2 + t • d) (d) t := by
      simpa using ((hasDerivAt_id t).smul_const (d)).const_add (π e.2)
    have hnear : ∀ᶠ r in 𝓝 t, (π e.2 + r • d, s) ∈ O :=
      (hl.continuous.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds ht)
    exact (h₂.congr_of_eventuallyEq (hnear.mono fun r hr ↦ (hval _ hr).2)).unique h₁
  refine ⟨c, fun y ↦ φL (π y.2 - π e.2), hcc 0 hO0, ?_, hne 0 hO0, ?_, ?_, by simp, ?_⟩
  · simpa [c] using (huniq (e.2, s) hpW (hin e he)).2
  · filter_upwards [eventually_eventually_nhds.2 hev] with t ht
    refine ⟨(hval _ ht.self_of_nhds).1, fun hd hh ↦ hd ?_⟩
    have hsh : ContDiffAt ℝ ∞ (fun r ↦ c (t + r)) 0 :=
      ContDiffAt.comp (g := c) (0 : ℝ) (by simpa using hcc t ht.self_of_nhds)
        (contDiff_const.add contDiff_id).contDiffAt
    have hdv : deriv (fun r ↦ c (t + r)) 0 ≠ 0 := by
      rw [deriv_comp_const_add, add_zero]
      exact hne t ht.self_of_nhds
    have h1 := (isHorizontalIn_iff hv h0 hh.1 hsh (by simp) hdv
      (((continuous_const.add continuous_id).tendsto' (0 : ℝ) t (by simp)).eventually
        (ht.mono fun r hr ↦ (hval _ hr).1))).1 hh
    rwa [heightDeriv, iteratedDeriv_one,
      deriv_comp_const_add (f := fun r ↦ c r (Fin.last k)), add_zero] at h1
  · exact (φL.continuous.comp
      ((π.continuous.comp continuous_snd).sub continuous_const)).continuousAt
  · filter_upwards [(continuous_snd.prodMk continuous_const).continuousAt.eventually
      (hW.mem_nhds (show ((e.2, s) : (Fin (k + 1) → ℝ) × P) ∈ W from hpW))] with y hyW hy
    have hsum : ∀ a : T, φL a • d = a := fun a ↦ hφ a
    refine Prod.ext (h0 s y hy).symm ?_
    change sec (π e.2 + φL (π y.2 - π e.2) • d, s) = y.2
    rw [hsum, add_sub_cancel]
    exact (huniq _ hyW (hin y hy)).2

/-- **Isolation at framed height.** Near a point with framed height of a member without heights no
other point is horizontal or has the same height. -/
theorem eventually_eq_of_isFramedAt (hv : IsMemberFamily 1 v) {s : P}
    (h0 : ∀ s, ∀ y ∈ (v s).part 0, y.1 = 0) {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v s).part 0) {w : Fin (k + 1) → ℝ}
    (hf : IsFramedAt {y | ((0, y) : Canon.Bordism.Ambient (k + 1)) ∈ (v s).part 0} e.2 w) :
    ∀ᶠ y in 𝓝 e, y ∈ (v s).part 0 →
      (IsHorizontalIn (v s) y → y = e) ∧ (timeHeight y = timeHeight e → y = e) := by
  obtain ⟨c, τ, hcc, hc0, hcd, hmem, hτ, hτe, hcτ⟩ := exists_smoothMemberCurve hv h0 he
  have hfc : ContDiffAt ℝ ∞ (fun t ↦ c t (Fin.last k)) 0 := contDiffAt_pi.1 hcc _
  have hne : deriv (fun t ↦ c t (Fin.last k)) 0 ≠ 0 ∨
      iteratedDeriv 2 (fun t ↦ c t (Fin.last k)) 0 ≠ 0 ∨
      iteratedDeriv 3 (fun t ↦ c t (Fin.last k)) 0 ≠ 0 := by
    rcases hf c hcc hc0 hcd (hmem.mono fun t ht ↦ ht.1) with h | h | h | h
    · exact Or.inl (by simpa [heightData, heightDeriv, iteratedDeriv_one] using h)
    · exact Or.inr (Or.inl h.ne')
    · exact Or.inr (Or.inl h.1.ne)
    · exact Or.inr (Or.inr (left_ne_zero_of_mul h.ne'))
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
      ¬ IsHorizontalIn (v s) (0, c t) ∧ c t (Fin.last k) ≠ c 0 (Fin.last k) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_deriv_ne_zero hfc hne),
      eventually_nhdsWithin_iff.1 (eventually_ne_of_iteratedDeriv hfc hne), hmem]
      with t ht₁ ht₂ ht ht0
    exact ⟨ht.2 (ht₁ ht0), ht₂ ht0⟩
  have hkey' := hτ.eventually (p := fun t ↦ t ≠ 0 → ¬ IsHorizontalIn (v s) (0, c t) ∧
    c t (Fin.last k) ≠ c 0 (Fin.last k)) (by rw [hτe]; exact key)
  filter_upwards [hcτ, hkey'] with y hyc hkey hy
  by_cases ht : τ y = 0
  · have : y = e := by
      rw [← hyc hy, ht, hc0]
      exact Prod.ext (h0 s e he).symm rfl
    exact ⟨fun _ ↦ this, fun _ ↦ this⟩
  · obtain ⟨h₁, h₂⟩ := hkey ht
    rw [hyc hy] at h₁
    refine ⟨fun hh ↦ absurd hh h₁, fun hh ↦ absurd ?_ h₂⟩
    rw [hc0]
    exact (congrArg (fun a : Canon.Bordism.Ambient (k + 1) ↦ a.2 (Fin.last k)) (hyc hy)).trans hh

end TangleGeneral.Generation
