import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Descent
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Resolution
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ResolutionWindow
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.VerticalReframing

/-!
# Resolving a shadow into flat links

The crossings of a regular shadow away from a closed set of the surface are resolved inside small
windows off that set. So the link is a combination of flat links with the same shadow near the set
and the same winding signs.

## Main definitions

* `Canon.FramedLink.flatResolutions`

## Main results

* `Canon.SkeinModule.mk_mem_span_flatResolutions`
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The flat links with the shadow of `L` near `O` and with its winding signs. -/
def FramedLink.flatResolutions (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (O : Set F) :
    Set (FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :=
  {L' | L'.IsFlat ∧ (∃ N, IsOpen N ∧ O ⊆ N ∧ L'.shadow ∩ N = L.shadow ∩ N) ∧
    ∀ θ : F × openUnitInterval → Circle,
      MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (fun x => (θ x : ℂ)) →
        L'.windingSign θ = L.windingSign θ}

omit [FiniteDimensional ℝ E] in
/-- Resolutions of a link with the shadow near the set and the winding signs of `L` are
resolutions of `L`. -/
lemma FramedLink.flatResolutions_subset {L L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {O N : Set F} (hN : IsOpen N) (hON : O ⊆ N) (hsh : L₁.shadow ∩ N = L.shadow ∩ N)
    (hsign : ∀ θ : F × openUnitInterval → Circle,
      MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (fun x => (θ x : ℂ)) →
        L₁.windingSign θ = L.windingSign θ) :
    L₁.flatResolutions O ⊆ L.flatResolutions O := by
  rintro L' ⟨hf, ⟨N', hN', hON', he⟩, hs⟩
  refine ⟨hf, ⟨N' ∩ N, hN'.inter hN, subset_inter hON' hON, ?_⟩,
    fun θ hθ => (hs θ hθ).trans (hsign θ hθ)⟩
  rw [← inter_assoc, he, inter_assoc, inter_comm N', ← inter_assoc, hsh, inter_assoc]

variable [T2Space F]

/-- **Resolution.** A link with regular shadow is a combination of flat links with the same shadow
near a closed set off its crossings. -/
theorem SkeinModule.mk_mem_span_flatResolutions (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) {O : Set F} (hO : IsClosed O)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hr : L.IsRegularShadow I (Prod.fst : F × openUnitInterval → F))
    (hdis : Disjoint (L.shadowCrossings (Prod.fst : F × openUnitInterval → F)) O) :
    mk (thickeningOrientation o) R A L ∈
      Submodule.span R (mk (thickeningOrientation o) R A '' L.flatResolutions O) := by
  induction hn : (L.shadowCrossings (Prod.fst : F × openUnitInterval → F)).ncard
    using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  subst hn
  have hfin := FramedLink.finite_shadowCrossings contMDiff_fst hE hr
  rcases eq_empty_or_nonempty (L.shadowCrossings (Prod.fst : F × openUnitInterval → F)) with
    h0 | ⟨x, hx⟩
  · obtain ⟨L', e, r, hv, hc, hmk⟩ := SkeinAlgebra.exists_mk_eq_smul_isVerticallyFramed o R A hE L
      fun i t => hr.immersed i t
    have himg : L'.image = L.image := by
      ext y
      simp only [FramedLink.mem_image_iff]
      exact ⟨fun ⟨j, t, h⟩ => ⟨e.symm j, t, by rw [← hc, e.apply_symm_apply]; exact h⟩,
        fun ⟨i, t, h⟩ => ⟨e i, t, (hc i t).trans h⟩⟩
    have hflat : L'.IsFlat := ⟨hv, fun y hy z hz hyz => by
      by_contra hne
      rw [himg] at hy hz
      exact eq_empty_iff_forall_notMem.1 h0 _ ⟨y, hy, z, hz, hne, rfl, hyz.symm⟩⟩
    refine (show mk (thickeningOrientation o) R A L = r • mk (thickeningOrientation o) R A L'
      from hmk) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨L', ⟨hflat, ⟨univ, isOpen_univ,
        subset_univ _, by rw [FramedLink.shadow, himg]; rfl⟩, fun θ _ => ?_⟩, rfl⟩)
    exact (Fintype.prod_equiv e _ _ fun i => by simp only [hc]).symm
  have hxO : Oᶜ ∈ 𝓝 x := hO.isOpen_compl.mem_nhds (disjoint_left.1 hdis hx)
  obtain ⟨W, Ψ, hΨ, K, hW0, hWO, hiso, hproj, -, -, hbox, hover⟩ :=
    FramedLink.exists_crossing_box hE (thickeningOrientation o)
      (isIntervalBundleWithZeroSection_prod I F) hr hx hxO
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple W.isPositiveEmbedding hbox
  rw [mk_eq_mk_of_isIsotopic hiso,
    mk_kauffmanTriple ⟨W.space, K, W.isPositiveEmbedding, hbox, hA, hB⟩]
  have himg : (hΨ.member 1).image = L.image := by
    ext y
    simp only [FramedLink.mem_image_iff]
    exact exists_congr fun i => exists_congr fun t =>
      by rw [show (hΨ.member 1).curve i t = L.curve i t from hproj i (1, t)]
  set B : Set F := W.base '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hB' : IsClosed B :=
    ((isCompact_Icc.prod isCompact_Icc).image W.isSurfaceWindow.1.continuous).isClosed
  have hless : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))}
      {L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      (∀ q ∈ T, q 2 = 0) → (∀ q ∈ T ∩ modelBox, q ∉ smoothingCore → q ∈ crossingModel) →
      AgreesWith W.space K T L₁ →
      mk (thickeningOrientation o) R A L₁ ∈
        Submodule.span R (mk (thickeningOrientation o) R A '' L.flatResolutions O) := by
    intro T L₁ hT₀ hT₁ hT
    obtain ⟨hr₁, hc₁⟩ := FramedLink.isRegularShadow_of_agreesWith contMDiff_fst hT₀ hT₁
      (hr.of_image_eq contMDiff_fst himg) hbox (fun y hy => hover y (himg ▸ hy)) hT
    rw [show (hΨ.member 1).shadowCrossings (Prod.fst : F × openUnitInterval → F) =
        L.shadowCrossings Prod.fst by simp only [FramedLink.shadowCrossings, himg], hW0] at hc₁
    refine Submodule.span_mono (image_mono
      (FramedLink.flatResolutions_subset (L := L) (L₁ := L₁) hB'.isOpen_compl (fun y hy hyB =>
        hWO (image_subset_range _ _ hyB) hy) ?_ fun θ hθ => ?_))
      (ih _ ((ncard_le_ncard hc₁ (hfin.subset sdiff_subset)).trans_lt
        (ncard_sdiff_singleton_lt_of_mem hx hfin)) L₁ hr₁
        (hdis.mono_left (hc₁.trans sdiff_subset)) rfl)
    · have hout : ∀ (q : EuclideanSpace ℝ (Fin 3)), q ∈ modelBox → (W.space q).1 ∈ B :=
        fun q hq => ⟨planeProj q, ⟨⟨(abs_lt.1 (hq 0)).1.le, (abs_lt.1 (hq 0)).2.le⟩,
          ⟨(abs_lt.1 (hq 1)).1.le, (abs_lt.1 (hq 1)).2.le⟩⟩, (W.proj_space q).symm⟩
      rw [FramedLink.shadow, FramedLink.shadow, ← himg, image_of_agreesWith hT,
        image_of_agreesWith hbox, image_union, image_union]
      ext y
      refine ⟨fun hy => ⟨hy.1.imp id ?_, hy.2⟩, fun hy => ⟨hy.1.imp id ?_, hy.2⟩⟩ <;>
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact absurd (hout q hq.2) hy.2
    · rw [← FramedLink.windingSign_eq_of_agreesWith W.isPositiveEmbedding hθ hbox hT]
      have hθc : Continuous θ := IsInducing.subtypeVal.continuous_iff.2 hθ.continuous
      exact (FramedLink.windingSign_eq_of_isIsotopic hθc hiso).symm
  exact add_mem
    (Submodule.smul_mem _ _ (hless (fun q hq => hq.2)
      (fun q hq hc => (Skein.mem_smoothing_iff_of_notMem_core hq.2 hc).1.1 hq.1) hA))
    (Submodule.smul_mem _ _ (hless (fun q hq => hq.2)
      (fun q hq hc => (Skein.mem_smoothing_iff_of_notMem_core hq.2 hc).2.1 hq.1) hB))

end Canon

end
