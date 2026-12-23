import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Site
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Model charts about a plane region

Coordinates of space about the square less a disc in the plane are replaced by a chart which
agrees with them in the plane to first order and is affine along the verticals; a thin box of it
avoids any closed set that the plane region avoids.

## Main results

* `HandleCalculus.Detour.exists_isModelChart`
-/

noncomputable section

open Set Filter Real Function Module
open scoped ContDiff Topology

namespace HandleCalculus.Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The square `|x|, |y| ≤ 5` less the open disc of squared radius `1 - η`. -/
def plate (η : ℝ) : Set (ℝ × ℝ) :=
  {P | 1 - η ≤ P.1 ^ 2 + P.2 ^ 2 ∧ |P.1| ≤ 5 ∧ |P.2| ≤ 5}

/-- The plate is compact. -/
theorem isCompact_plate (η : ℝ) : IsCompact (plate η) := by
  have hc : IsClosed (plate η) := by
    simp only [plate, ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le (by fun_prop)
      continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
  exact ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).prod
    (isCompact_Icc (a := (-5 : ℝ)) (b := 5))).of_isClosed_subset hc
      fun P hP => ⟨abs_le.1 hP.2.1, abs_le.1 hP.2.2⟩

/-- **A chart affine along the verticals.** Coordinates `q₀` near the plate give a model chart with
the same first order jet on it, which does not come back to the line for a length `ε` beyond its
ends and whose box avoids closed sets `A ε` that the plate avoids. -/
theorem exists_isModelChart {O : Set Model} (hO : IsOpen O) {q₀ : Model → E3}
    (hq : ContDiffOn ℝ ∞ q₀ O) (hinj : InjOn q₀ O)
    (himm : ∀ p ∈ O, Injective (fderiv ℝ q₀ p)) {η : ℝ} (hη : 0 < η)
    (hD : ∀ P ∈ plate η, ((P, 0) : Model) ∈ O) {A : ℝ → Set E3} (hA : ∀ ε, 0 < ε → IsClosed (A ε))
    (hAq : ∀ ε, 0 < ε → ∀ P ∈ plate η, q₀ (P, 0) ∉ A ε) :
    ∃ (q : Model → E3) (δ ε : ℝ), IsModelChart η δ q ∧ 0 < ε ∧
      (∀ P ∈ plate η, q (P, 0) = q₀ (P, 0) ∧ fderiv ℝ q (P, 0) = fderiv ℝ q₀ (P, 0)) ∧
      Disjoint (q '' box η δ) (A ε) ∧
      ∀ X, 5 ≤ |X| → |X| < 5 + ε → ((X, -3), 0) ∈ O ∧ q₀ ((X, -3), 0) ∉ q '' box η δ := by
  set proj : Model → Model := fun p => (p.1, 0)
  set Dom : Set Model := proj ⁻¹' O
  have hDom : IsOpen Dom := hO.preimage (by fun_prop)
  set q : Model → E3 := fun p => q₀ (p.1, 0) + p.2 • fderiv ℝ q₀ (p.1, 0) (0, 1)
  have hV : ContDiffOn ℝ ∞ (fun p => fderiv ℝ q₀ (proj p) ((0 : ℝ × ℝ), (1 : ℝ))) Dom :=
    ((hq.fderiv_of_isOpen hO (m := ∞) le_rfl).comp
      (contDiff_fst.prodMk contDiff_const).contDiffOn fun _ hp => hp).clm_apply contDiffOn_const
  have hqs : ContDiffOn ℝ ∞ q Dom :=
    (hq.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun _ hp => hp).add
      (contDiff_snd.contDiffOn.smul hV)
  have hflat : ∀ P : ℝ × ℝ, q (P, 0) = q₀ (P, 0) := fun P => by simp [q]
  have hjet : ∀ P : ℝ × ℝ, ((P, 0) : Model) ∈ O →
      fderiv ℝ q (P, 0) = fderiv ℝ q₀ (P, 0) := fun P hP => by
    have h1 : HasFDerivAt q₀ (fderiv ℝ q₀ (P, 0)) (P, 0) :=
      ((hq.contDiffAt (hO.mem_nhds hP)).differentiableAt (by simp)).hasFDerivAt
    set L : Model →L[ℝ] Model :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (0 : Model →L[ℝ] ℝ)
    have hp : HasFDerivAt proj L (P, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) _)
    have h2 := h1.comp (P, 0) hp
    have h3 : HasFDerivAt (fun p => fderiv ℝ q₀ (proj p) ((0 : ℝ × ℝ), (1 : ℝ))) _ (P, 0) :=
      ((hV.contDiffAt (hDom.mem_nhds hP)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt q _ (P, 0) := h2.fun_add (hasFDerivAt_snd.smul h3)
    rw [hd.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    show fderiv ℝ q₀ (P, 0) (v.1, 0) + ((0 : ℝ) • _ + v.2 • fderiv ℝ q₀ (P, 0) (0, 1)) = _
    rw [zero_smul, zero_add, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  set D : Set Model := plate η ×ˢ {0}
  have hDsub : ∀ p ∈ D, p = (p.1, 0) := fun p hp => Prod.ext rfl hp.2
  have hDc : IsCompact D := (isCompact_plate η).prod isCompact_singleton
  have hDO : D ⊆ Dom := fun p hp => hD _ hp.1
  have hat : ∀ p ∈ D, ContDiffAt ℝ ∞ q p := fun p hp => hqs.contDiffAt (hDom.mem_nhds (hDO hp))
  have hinjD : InjOn q D := fun p hp p' hp' e => by
    rw [hDsub p hp, hDsub p' hp', hflat, hflat] at e
    rw [hDsub p hp, hDsub p' hp']
    exact hinj (hD _ hp.1) (hD _ hp'.1) e
  have hiD : ∀ p ∈ D, Injective (fderiv ℝ q p) := fun p hp => by
    rw [hDsub p hp, hjet _ (hD _ hp.1)]
    exact himm _ (hD _ hp.1)
  have hloc : ∀ p ∈ D, ∃ u ∈ 𝓝 p, InjOn q u := fun p hp => by
    let f : Model →L[ℝ] E3 := fderiv ℝ q p
    let e : Model ≃L[ℝ] E3 :=
      (LinearMap.linearEquivOfInjective f.toLinearMap (hiD p hp)
        (by simp)).toContinuousLinearEquiv
    have he : HasFDerivAt q (e : Model →L[ℝ] E3) p :=
      (((hat p hp).differentiableAt (by simp)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    set H := (hat p hp).toOpenPartialHomeomorph q he (by simp)
    exact ⟨H.source, H.open_source.mem_nhds
      ((hat p hp).mem_toOpenPartialHomeomorph_source he (by simp)), by
        have := H.injOn
        rwa [show (H : Model → E3) = q from (hat p hp).toOpenPartialHomeomorph_coe he (by simp)]
          at this⟩
  obtain ⟨V₀, hV₀, hDV₀, hinjV⟩ :=
    hinjD.exists_isOpen_superset hDc (fun p hp => (hat p hp).continuousAt) hloc
  set V₁ : Set Model := Dom ∩ V₀
  have hV₁ : IsOpen V₁ := hDom.inter hV₀
  -- a length beyond the ends
  have hend : ∀ X : ℝ, |X| = 5 → (((X, -3), 0) : Model) ∈ V₁ := fun X hX => by
    have h : (((X, -3), 0) : Model) ∈ D := ⟨⟨by nlinarith [sq_nonneg X], hX.le, by norm_num⟩, rfl⟩
    exact ⟨hDO h, hDV₀ h⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV₁ _ (hend 5 (by norm_num))
  obtain ⟨r', hr', hrV'⟩ := Metric.isOpen_iff.1 hV₁ _ (hend (-5) (by norm_num))
  have hε : 0 < min r r' := lt_min hr hr'
  -- where the chart is immersed and avoids the set
  set V : Set Model := V₁ ∩
    ((Dom ∩ (fun p => fderiv ℝ q p) ⁻¹' {f | Injective f}) ∩ (Dom ∩ q ⁻¹' (A (min r r'))ᶜ))
  have hVo : IsOpen V := hV₁.inter
    ((((hqs.fderiv_of_isOpen hDom (m := ∞) le_rfl).continuousOn).isOpen_inter_preimage hDom
      ContinuousLinearMap.isOpen_injective).inter
        (hqs.continuousOn.isOpen_inter_preimage hDom (hA _ hε).isOpen_compl))
  have hDV : D ⊆ V := fun p hp => ⟨⟨hDO hp, hDV₀ hp⟩, ⟨hDO hp, hiD p hp⟩, hDO hp, by
    show q p ∈ (A (min r r'))ᶜ
    rw [hDsub p hp, hflat]
    exact hAq _ hε _ hp.1⟩
  obtain ⟨u, v, -, hv, hPu, h0v, huv⟩ :=
    generalized_tube_lemma (isCompact_plate η) isCompact_singleton hVo hDV
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hbox : ∀ p ∈ box η δ, p.1 ∈ plate η ∧ p ∈ V := fun p ⟨h1, h2, h3, h4⟩ => by
    have hP : p.1 ∈ plate η := ⟨h1.le, h2.le, h3.le⟩
    exact ⟨hP, huv ⟨hPu hP, hδv (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])⟩⟩
  refine ⟨q, δ, min r r',
    { η_pos := hη
      δ_pos := hδ
      contDiffOn := hqs.mono fun p hp => hD _ (hbox p hp).1
      injOn := hinjV.mono fun p hp => (hbox p hp).2.1.2
      fderiv_injective := fun p hp => (hbox p hp).2.2.1.2
      affine := fun p hp => by
        rw [hflat, hjet _ (hD _ (hbox p hp).1)] },
    hε, fun P hP => ⟨hflat P, hjet P (hD P hP)⟩,
    disjoint_left.2 fun z ⟨p, hp, e⟩ hz => (hbox p hp).2.2.2.2 (show q p ∈ A (min r r') from e ▸ hz),
    fun X hX hX' => ?_⟩
  have hXV : (((X, -3), 0) : Model) ∈ V₁ := by
    rcases le_total 0 X with h | h
    · refine hrV ?_
      rw [abs_of_nonneg h] at hX hX'
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
        max_eq_left (le_max_right _ _), max_eq_left (abs_nonneg _), abs_of_nonneg (by linarith)]
      linarith [min_le_left r r']
    · refine hrV' ?_
      rw [abs_of_nonpos h] at hX hX'
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
        max_eq_left (le_max_right _ _), max_eq_left (abs_nonneg _), abs_of_nonpos (by linarith)]
      linarith [min_le_right r r']
  refine ⟨hXV.1, ?_⟩
  rintro ⟨p, hp, e⟩
  rw [← hflat (X, -3)] at e
  have := hinjV (hbox p hp).2.1.2 hXV.2 e
  subst this
  exact absurd hp.2.1 (not_lt.2 hX)

end HandleCalculus.Detour

end
