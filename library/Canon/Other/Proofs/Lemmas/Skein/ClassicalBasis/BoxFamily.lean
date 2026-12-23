import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxControl

/-!
# Families of curves stay close in boxes

In a smooth family of curves with fixed ends the points and the velocities in every box depend
continuously on the time, so closeness in a system of boxes with a strict bound is open in families.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- A smooth family of curves of the shapes of those of a diagram, with the same ends. -/
structure IsShapedFamily (B : CurveDiagram S) (F : ℝ → Fin B.numCurves → ℝ → S.carrier) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun p : ℝ × ℝ => F p.1 i p.2) (univ ×ˢ paramDomain (B.isArc i))
  periodic : ∀ s i, B.isArc i = false → Function.Periodic (F s i) 1
  end_eq : ∀ s, ∀ e ∈ B.ends, F s e.1 (endParam e.2) = B.curve e.1 (endParam e.2)

/-- A property of curves which in every smooth family with fixed ends holds at an open set of
times. -/
def IsOpenInFamilies (B : CurveDiagram S)
    (P : (Fin B.numCurves → ℝ → S.carrier) → Prop) : Prop :=
  ∀ F, B.IsShapedFamily F → ∀ s₀, P (F s₀) → ∀ᶠ s in 𝓝 s₀, P (F s)

lemma IsShapedFamily.isShapedCurves {F : ℝ → Fin B.numCurves → ℝ → S.carrier}
    (hF : B.IsShapedFamily F) (s : ℝ) : B.IsShapedCurves (F s) :=
  ⟨hF.periodic s, fun i => (hF.contMDiffOn i).comp (f := fun t : ℝ => (s, t))
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ ht => ⟨trivial, ht⟩⟩

/-- A change of time keeps a family of curves with fixed ends. -/
lemma IsShapedFamily.comp {F : ℝ → Fin B.numCurves → ℝ → S.carrier} (hF : B.IsShapedFamily F)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) : B.IsShapedFamily fun s => F (σ s) :=
  ⟨fun i => (hF.contMDiffOn i).comp (f := fun p : ℝ × ℝ => (σ p.1, p.2))
      ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun _ hp => ⟨trivial, hp.2⟩,
    fun s => hF.periodic (σ s), fun s => hF.end_eq (σ s)⟩

/-- The members of a smooth family of curves with fixed ends stay close for some time. -/
theorem BoxSystem.eventually_isClose (W : BoxSystem A B)
    {F : ℝ → Fin B.numCurves → ℝ → S.carrier} (hfam : B.IsShapedFamily F)
    {η₁ η s₀ : ℝ} (hη : η₁ < η) (h : W.IsClose η₁ (F s₀)) :
    ∀ᶠ s in 𝓝 s₀, W.IsClose η (F s) := by
  suffices key : ∀ x, ∀ᶠ s in 𝓝 s₀, (W.box x).IsCloseOn η (F s) by
    filter_upwards [eventually_all.2 key] with s hs
    exact ⟨hfam.end_eq s, hs⟩
  intro x
  set X := W.box x
  set κ := X.region.coords
  set i := X.curve
  refine (X.isCompact_domain.eventually_forall_of_forall_eventually
    (P := fun (s t : ℝ) => t ∈ X.domain → F s i t ∈ κ.source ∧
      ‖X.point (F s) t - X.point B.curve t‖ ≤ η ∧ ‖X.velocity (F s) t - X.velocity B.curve t‖ ≤ η)
    fun t₀ ht₀ => ?_).mono fun s hs t ht => hs t ht ht
  obtain ⟨hs₀, hp, hv⟩ := (h.isCloseOn x) t₀ ht₀
  set f : ℝ × ℝ → S.carrier := fun p => F p.1 i p.2
  set K : Set (ℝ × ℝ) := univ ×ˢ X.domain
  have hKs : K ⊆ univ ×ˢ paramDomain (B.isArc i) := prod_mono_right inter_subset_right
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f K := by
    have := (hfam.contMDiffOn i).mono hKs
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  obtain ⟨O, hO, hfO⟩ := continuousOn_iff'.1 hf.continuousOn _ κ.open_source
  have hmem : (s₀, t₀) ∈ O := ((Set.ext_iff.1 hfO (s₀, t₀)).1 ⟨hs₀, trivial, ht₀⟩).1
  have hsrc : ∀ p ∈ K ∩ O, f p ∈ κ.source := fun p hp => ((Set.ext_iff.1 hfO p).2 ⟨hp.2, hp.1⟩).1
  have hG : ContDiffOn ℝ ∞ (κ ∘ f) (K ∩ O) :=
    contMDiffOn_iff_contDiffOn.1 (κ.contMDiffOn_toFun.comp (hf.mono inter_subset_left) hsrc)
  have hu : UniqueDiffOn ℝ (K ∩ O) :=
    (uniqueDiffOn_univ.prod (W.uniqueDiffOn_domain x)).inter hO
  have hvel : ∀ p ∈ K ∩ O,
      X.velocity (F p.1) p.2 = fderivWithin ℝ (κ ∘ f) (K ∩ O) p (0, 1) := by
    intro p hp
    have hline : HasDerivWithinAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ))
        (X.domain ∩ Prod.mk p.1 ⁻¹' O) p.2 :=
      (hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _)
    have hmaps : MapsTo (fun t : ℝ => (p.1, t)) (X.domain ∩ Prod.mk p.1 ⁻¹' O) (K ∩ O) :=
      fun t ht => ⟨⟨trivial, ht.1⟩, ht.2⟩
    have h1 := ((hG.differentiableOn (by simp)) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
      hline hmaps
    have hc := (hfam.isShapedCurves p.1).contMDiffOn i
    have h2 : HasDerivWithinAt (κ ∘ F p.1 i) (X.velocity (F p.1) p.2)
        (X.domain ∩ Prod.mk p.1 ⁻¹' O) p.2 :=
      (PlaneCoords.hasDerivWithinAt_comp hc hp.1.2.2 (hsrc p hp)).mono
        (inter_subset_left.trans inter_subset_right)
    exact (((W.uniqueDiffOn_domain x).inter (hO.preimage (Continuous.prodMk_right p.1))) p.2
      ⟨hp.1.2, hp.2⟩).eq_deriv _ h2 h1
  have hcv : ContinuousOn (fun p : ℝ × ℝ => X.velocity (F p.1) p.2) (K ∩ O) :=
    ((hG.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).congr hvel
  have hpK : (s₀, t₀) ∈ K ∩ O := ⟨⟨trivial, ht₀⟩, hmem⟩
  have hsnd : ContinuousWithinAt (fun p : ℝ × ℝ => X.point B.curve p.2) (K ∩ O) (s₀, t₀) :=
    (X.continuousOn_point B.isShapedCurves (fun t ht => X.source t ht) t₀ ht₀).comp
      (f := fun p : ℝ × ℝ => p.2) (x := (s₀, t₀))
      continuous_snd.continuousWithinAt fun p hp => hp.1.2
  have hsnd' : ContinuousWithinAt (fun p : ℝ × ℝ => X.velocity B.curve p.2) (K ∩ O) (s₀, t₀) :=
    (X.continuousOn_velocity B.isShapedCurves (W.uniqueDiffOn_domain x) X.source t₀ ht₀).comp
        (f := fun p : ℝ × ℝ => p.2) (x := (s₀, t₀))
      continuous_snd.continuousWithinAt fun p hp => hp.1.2
  have e1 := (((hG.continuousOn _ hpK).sub hsnd).norm.eventually_lt_const (hp.trans_lt hη))
  have e2 := (((hcv _ hpK).sub hsnd').norm.eventually_lt_const (hv.trans_lt hη))
  filter_upwards [eventually_nhdsWithin_iff.1 (e1.and e2), hO.mem_nhds hmem] with p hp hpO
  intro ht
  have hpm : p ∈ K ∩ O := ⟨⟨trivial, ht⟩, hpO⟩
  exact ⟨hsrc p hpm, (hp hpm).1.le, (hp hpm).2.le⟩

/-- To be closer than a bound in a system is open in families. -/
theorem BoxSystem.isOpenInFamilies_isClose (W : BoxSystem A B) (η : ℝ) :
    B.IsOpenInFamilies fun c => ∃ η₁ < η, W.IsClose η₁ c := fun F hF s₀ ⟨η₁, hη, h⟩ => by
  filter_upwards [W.eventually_isClose hF (show η₁ < (η₁ + η) / 2 by linarith) h] with s hs
  exact ⟨_, by linarith, hs⟩

end Canon.MarkedSurface.CurveDiagram

end
