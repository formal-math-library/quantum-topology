import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints

/-!
# Inflections persist

At an inflection at which a curve of a family is bent the derivative of the slope changes its
sign, so the nearby members have inflections nearby.

## Main results

* `TangleGeneral.Generation.eventually_exists_isInflectionAt`: they exist.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

/-- Where a function vanishes with nonzero derivative it takes values of both signs nearby, on
either side. -/
theorem exists_mul_neg_of_deriv_ne {f : ℝ → ℝ} {a : ℝ} (hf : f a = 0) (hd : deriv f a ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ a₁ ∈ Ioo (a - δ) a, ∃ a₂ ∈ Ioo a (a + δ), f a₁ * f a₂ < 0 := by
  have hlim := hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hpos : ∀ᶠ t in 𝓝[≠] a, 0 < deriv f a * slope f a t :=
    (hlim.const_mul (deriv f a)).eventually_const_lt (mul_self_pos.2 hd)
  obtain ⟨a₁, h₁, hI₁⟩ := ((hpos.filter_mono (nhdsWithin_mono a fun t (ht : t ∈ Iio a) ↦
      ne_of_lt ht)).and
    (Ioo_mem_nhdsLT (sub_lt_self a hδ))).exists
  obtain ⟨a₂, h₂, hI₂⟩ := ((hpos.filter_mono (nhdsWithin_mono a fun t (ht : t ∈ Ioi a) ↦
      ne_of_gt ht)).and
    (Ioo_mem_nhdsGT (lt_add_of_pos_right a hδ))).exists
  refine ⟨a₁, hI₁, a₂, hI₂, ?_⟩
  rw [slope_def_field, hf, sub_zero, mul_div_assoc'] at h₁ h₂
  have e₁ : deriv f a * f a₁ < 0 :=
    ((div_pos_iff.1 h₁).resolve_left fun h ↦ (sub_neg.2 hI₁.2).not_gt h.2).1
  have e₂ : 0 < deriv f a * f a₂ := (div_pos_iff_of_pos_right (sub_pos.2 hI₂.1)).1 h₂
  nlinarith [mul_neg_of_neg_of_pos e₁ e₂, mul_self_pos.2 hd]

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- A function continuous near a point, with a zero there crossed along the line, has zeros nearby
on all nearby lines. -/
theorem eventually_exists_zero {φ : ℝ × P → ℝ} {a : ℝ} {p : P} {N : Set (ℝ × P)}
    (hN : N ∈ 𝓝 (a, p)) (hc : ∀ r ∈ N, ContinuousAt φ r) (h0 : φ (a, p) = 0)
    (hd : deriv (fun t ↦ φ (a + t, p)) 0 ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∃ t, (a + t, q) ∈ N ∧ φ (a + t, q) = 0 := by
  obtain ⟨I, hI, Q, hQ, hIQ⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hI
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨t₁, ht₁, t₂, ht₂, hneg⟩ :=
    exists_mul_neg_of_deriv_ne (f := fun t ↦ φ (a + t, p)) (by simpa using h0) hd hδ
  have hin : ∀ t ∈ Icc t₁ t₂, ∀ q ∈ Q, (a + t, q) ∈ N := fun t ht q hq ↦
    hIQ ⟨hball ⟨by linarith [ht.1, ht₁.1], by linarith [ht.2, ht₂.2]⟩, hq⟩
  have hlt : t₁ ≤ t₂ := (ht₁.2.trans ht₂.1).le
  have hcont : ∀ t ∈ Icc t₁ t₂, ContinuousAt (fun q ↦ φ (a + t, q)) p := fun t ht ↦
    ContinuousAt.comp (g := φ) (hc _ (hin t ht _ (mem_of_mem_nhds hQ)))
      (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hQ, ((hcont t₁ ⟨le_rfl, hlt⟩).mul
    (hcont t₂ ⟨hlt, le_rfl⟩)).eventually_lt_const hneg] with q hq hprod
  have hcq : ContinuousOn (fun t ↦ φ (a + t, q)) (Icc t₁ t₂) := fun t ht ↦
    (ContinuousAt.comp (g := φ) (f := fun t : ℝ ↦ (a + t, q)) (hc _ (hin t ht _ hq))
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (a + t, q)) t)).continuousWithinAt
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Icc t₁ t₂, φ (a + t, q) = 0 := by
    rcases mul_neg_iff.1 hprod with h | h
    · exact intermediate_value_Icc' hlt hcq ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc hlt hcq ⟨h.1.le, h.2.le⟩
  exact ⟨t, hin t ht q hq, hzero⟩

/-- Along a chart the derivatives of the slope of the lines of a family are those along the fibres
of one function. -/
theorem exists_slopeDeriv {g : ℝ × P → Fin (k + 1) → ℝ} {O : Set (ℝ × P)} (hO : IsOpen O)
    (hg : IsSmoothAlongFibres g O) :
    ∃ f₁ : ℝ × P → ℝ, let O' := O ∩ (fun q ↦ fibreDeriv g q 1) ⁻¹' {u | horizontalCoords u ≠ 0}
      IsOpen O' ∧ ContinuousOn f₁ O' ∧ ∀ q ∈ O',
        deriv (pathSlope fun a ↦ g (a, q.2)) q.1 = f₁ q ∧
          deriv (deriv (pathSlope fun a ↦ g (a, q.2))) q.1 = deriv (fun a ↦ f₁ (a, q.2)) q.1 := by
  let v : ℝ × P → Fin (k + 1) → ℝ := fun q ↦ fibreDeriv g q 1
  have hv : IsSmoothAlongFibres v O :=
    (hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))
  let O' : Set (ℝ × P) := O ∩ v ⁻¹' {u | horizontalCoords u ≠ 0}
  have hO' : IsOpen O' := hv.continuousOn.isOpen_inter_preimage hO isOpen_horizontalCoords_ne_zero
  let f : ℝ × P → ℝ := fun q ↦ vectorSlope (v q)
  have hf : IsSmoothAlongFibres f O' :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) isOpen_horizontalCoords_ne_zero
      contDiffOn_vectorSlope
      (W := {u : Fin (k + 1) → ℝ | horizontalCoords u ≠ 0} ×ˢ univ) fun q hq ↦ hq.1).comp
        (hv.mono inter_subset_left) hO'
        (isOpen_horizontalCoords_ne_zero.prod isOpen_univ) fun q hq ↦ ⟨hq.2, trivial⟩
  have hline : ∀ q ∈ O', ∀ᶠ a in 𝓝 q.1, (a, q.2) ∈ O' := fun q hq ↦
    (hO'.preimage (Continuous.prodMk_left q.2)).mem_nhds hq
  have hd : ∀ r ∈ O', deriv (pathSlope fun a ↦ g (a, r.2)) r.1 = fibreDeriv f r 1 := fun r hr ↦
    EventuallyEq.deriv_eq ((hline r hr).mono fun a ha ↦
      congrArg vectorSlope (hg.hasFDerivAt ha.1).hasDerivAt.deriv) |>.trans
        (hf.hasFDerivAt hr).hasDerivAt.deriv
  exact ⟨fun q ↦ fibreDeriv f q 1, hO',
    ((hf.fibreDeriv hO').comp_left (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).continuousOn,
    fun q hq ↦ ⟨hd q hq, EventuallyEq.deriv_eq ((hline q hq).mono fun a ha ↦ hd (a, q.2) ha)⟩⟩

/-- **Inflections persist.** Near an inflection at which a member of a family is bent the nearby
members have inflections. -/
theorem eventually_exists_isInflectionAt (hS : IsFibrewiseSubmanifold 1 S)
    {p : (Fin (k + 1) → ℝ) × P} (hp : p ∈ S) {w : Fin (k + 1) → ℝ} {ξ : Fin k → ℝ}
    (hb : IsBentAt (fibreSet S p.2) p.1 w ξ) (hi : IsInflectionAt (fibreSet S p.2) p.1)
    {U : Set (Fin (k + 1) → ℝ)} (hU : U ∈ 𝓝 p.1) :
    ∀ᶠ q in 𝓝 p.2, ∃ y ∈ U, (y, q) ∈ S ∧ IsInflectionAt (fibreSet S q) y := by
  obtain ⟨O, W, g, τ, hO, hW, hpW, hg, hτ, hgS, hback, hfac⟩ := exists_lineChart hS hp
  -- the slope and its derivatives along the chart
  obtain ⟨f₁, hO', hf₁, hs₁⟩ := exists_slopeDeriv hO hg
  let v : ℝ × P → Fin (k + 1) → ℝ := fun q ↦ fibreDeriv g q 1
  let O' : Set (ℝ × P) := O ∩ v ⁻¹' {u | horizontalCoords u ≠ 0}
  have hgd : ∀ q ∈ O, HasDerivAt (fun a ↦ g (a, q.2)) (v q) q.1 := fun q hq ↦
    (hg.hasFDerivAt hq).hasDerivAt
  -- the derivative of the slope at the chart time of a point of the window
  let φ : ℝ × P → ℝ := fun r ↦ f₁ (τ (g r), r.2)
  let c : ℝ → Fin (k + 1) → ℝ := fun t ↦ g (τ p.1 + t, p.2)
  obtain ⟨ha, hga⟩ := hback p hpW hp
  set a₀ := τ p.1
  have hadd : ContDiff ℝ ∞ fun t : ℝ ↦ a₀ + t := contDiff_const.add contDiff_id
  have hc : ContDiffAt ℝ ∞ c 0 :=
    ContDiffAt.comp (g := fun a ↦ g (a, p.2)) (0 : ℝ) (by rw [add_zero]; exact hg.1 _ ha)
      hadd.contDiffAt
  have hc0 : c 0 = p.1 := by simpa [c] using hga
  have hcd : deriv c 0 = v (a₀, p.2) := by
    rw [deriv_comp_const_add (fun a ↦ g (a, p.2)), add_zero]
    exact (hgd _ ha).deriv
  have hcA : ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p.2 := by
    have hcont : Continuous fun t : ℝ ↦ ((a₀ + t, p.2) : ℝ × P) := by fun_prop
    exact (hcont.continuousAt.eventually (hO.mem_nhds (by simpa using ha))).mono
      fun t ht ↦ (hgS _ ht).1
  obtain ⟨hfor, hbend⟩ := hb c hc hc0 (hcd ▸ (hgS _ ha).2) hcA
  have ha' : (a₀, p.2) ∈ O' := ⟨ha, fun h0 ↦ by
    rw [hcd, h0, dotProduct_zero, mul_zero] at hfor
    exact lt_irrefl _ hfor⟩
  have hshift : pathSlope c = fun t ↦ pathSlope (fun a ↦ g (a, p.2)) (a₀ + t) :=
    funext fun t ↦ congrArg vectorSlope (deriv_comp_const_add (fun a ↦ g (a, p.2)) a₀ t)
  have e₁ : f₁ (a₀, p.2) = 0 := by
    rw [← (hs₁ _ ha').1]
    have := hi c hc hc0 (hcd ▸ (hgS _ ha).2) hcA
    rwa [hshift, deriv_comp_const_add (pathSlope fun a ↦ g (a, p.2)), add_zero] at this
  have e₂ : deriv (fun a ↦ f₁ (a, p.2)) a₀ ≠ 0 := by
    have h2 := hbend (hi c hc hc0 (hcd ▸ (hgS _ ha).2) hcA)
    rw [← (hs₁ _ ha').2]
    intro h0
    rw [hshift, show deriv (fun t ↦ pathSlope (fun a ↦ g (a, p.2)) (a₀ + t)) =
      fun t ↦ deriv (pathSlope fun a ↦ g (a, p.2)) (a₀ + t) from
        funext fun t ↦ deriv_comp_const_add (pathSlope fun a ↦ g (a, p.2)) a₀ t,
      deriv_comp_const_add (deriv (pathSlope fun a ↦ g (a, p.2))), add_zero,
      show deriv (deriv (pathSlope fun a ↦ g (a, p.2))) a₀ = 0 from h0, mul_zero] at h2
    exact lt_irrefl _ h2
  obtain ⟨-, hα1, -⟩ := hfac p hpW hp c hc hc0 (hcd ▸ (hgS _ ha).2) hcA
  have hdiff : DifferentiableAt ℝ (fun t ↦ τ (c t)) 0 := differentiableAt_of_deriv_ne_zero hα1
  have hφ0 : φ (a₀, p.2) = 0 := by
    change f₁ (τ (g (a₀, p.2)), p.2) = 0
    rw [hga]
    exact e₁
  have hφd : deriv (fun t ↦ φ (a₀ + t, p.2)) 0 ≠ 0 := by
    have h : HasDerivAt (fun t ↦ φ (a₀ + t, p.2))
        (deriv (fun a ↦ f₁ (a, p.2)) a₀ * deriv (fun t ↦ τ (c t)) 0) 0 :=
      HasDerivAt.comp (h₂ := fun a ↦ f₁ (a, p.2)) (h := fun t ↦ τ (c t)) 0
        (by rw [hc0]; exact (differentiableAt_of_deriv_ne_zero e₂).hasDerivAt) hdiff.hasDerivAt
    rw [h.deriv]
    exact mul_ne_zero e₂ hα1
  -- where the test is continuous
  let N : Set (ℝ × P) := {r | r ∈ O ∧ g r ∈ interior U ∧ (g r, r.2) ∈ W ∧ (τ (g r), r.2) ∈ O'}
  have hgc : ∀ r ∈ O, ContinuousAt g r := fun r hr ↦ hg.continuousOn.continuousAt (hO.mem_nhds hr)
  have hN : N ∈ 𝓝 (a₀, p.2) := by
    have h₁ := hgc _ ha
    have hU' : interior U ∈ 𝓝 (g (a₀, p.2)) := by
      rw [hga]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU)
    have hW' : W ∈ 𝓝 (g (a₀, p.2), p.2) := by
      rw [hga]
      exact hW.mem_nhds hpW
    have hO'' : O' ∈ 𝓝 (τ (g (a₀, p.2)), p.2) := by
      rw [hga]
      exact hO'.mem_nhds ha'
    filter_upwards [hO.mem_nhds ha, h₁.preimage_mem_nhds hU',
      (h₁.prodMk continuousAt_snd).preimage_mem_nhds hW',
      ((hτ.continuousAt.comp h₁).prodMk continuousAt_snd).preimage_mem_nhds hO''] with r r₁ r₂ r₃ r₄
    exact ⟨r₁, r₂, r₃, r₄⟩
  have hφc : ∀ r ∈ N, ContinuousAt φ r := fun r hr ↦
    ContinuousAt.comp (g := f₁) (f := fun r : ℝ × P ↦ (τ (g r), r.2))
      (hf₁.continuousAt (hO'.mem_nhds hr.2.2.2))
      ((hτ.continuousAt.comp (hgc r hr.1)).prodMk continuousAt_snd)
  filter_upwards [eventually_exists_zero hN hφc hφ0 hφd] with q hq
  obtain ⟨t, ⟨hrO, hrU, hrW, hrO'⟩, hzero⟩ := hq
  refine ⟨g (a₀ + t, q), interior_subset hrU, (hgS _ hrO).1, fun d hd hd0 hdne hdA ↦ ?_⟩
  obtain ⟨hα, hα1', he⟩ := hfac (g (a₀ + t, q), q) hrW (hgS _ hrO).1 d hd hd0 hdne hdA
  obtain ⟨-, -, e₃, -⟩ := pathSlope_data_of_comp (G := fun a ↦ g (a, q))
    (a := τ (g (a₀ + t, q))) (hg.1 _ hrO'.1)
    (by rw [(hgd (_, q) hrO'.1).deriv]; exact hrO'.2) hα (congrArg τ hd0) hα1' he
  rw [e₃, (hs₁ (τ (g (a₀ + t, q)), q) hrO').1]
  exact mul_eq_zero_of_right _ hzero

end TangleGeneral.Generation
