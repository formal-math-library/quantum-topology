import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Relation

/-!
# Links in a surgered bordism pulled back to the exterior

A framed link inside a surgered bordism is pushed off the new cores by an isotopy supported in the
interior, so up to isotopy it comes by the gluing map from a link in the exterior of the old tubes.

## Main results

* `Canon.Bordism.IsSurgeryAlong.exists_pulledLink`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [Nonempty M]

/-- A framed link in the image of an open set, on which a map is injective and a local
diffeomorphism, comes from a framed link in the open set. -/
theorem FramedLink.exists_band_eq_of_injOn {f : M → N} {O : Set M} (hO : IsOpen O)
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt I J ∞ f x) (hinj : InjOn f O) (L : FramedLink J N)
    (hL : L.image ⊆ f '' O) :
    ∃ (b : Fin L.numComponents → ℝ → TangentBundle I M), IsFramedLinkBand b ∧
      ∀ i t, (b i t).proj ∈ O ∧ tangentMap I J f (b i t) = L.band i t := by
  set χ := invFunOn f O
  have hmem : ∀ i t, ∃ a ∈ O, f a = (L.band i t).proj := fun i t =>
    hL (L.proj_band_mem_image i t)
  have hχ : ∀ i t, IsLocalDiffeomorphAt J I ∞ χ (L.band i t).proj := fun i t => by
    obtain ⟨a, ha, e⟩ := hmem i t
    rw [← e]
    refine (hf a ha).of_comp_right
      (((Diffeomorph.refl I M ∞).isLocalDiffeomorph a).congr_of_eventuallyEq ?_)
    filter_upwards [hO.mem_nhds ha] with z hz using hinj.leftInvOn_invFunOn hz
  refine ⟨_, L.isFramedLinkBand.map_at_injOn (fun i j s t e => ?_) hχ,
    fun i t => ⟨invFunOn_mem (hmem i t), ?_⟩⟩
  · exact (invFunOn_eq (hmem i s)).symm.trans ((congrArg f e).trans (invFunOn_eq (hmem j t)))
  · have he : f ∘ χ =ᶠ[𝓝 (L.band i t).proj] id := by
      obtain ⟨a, ha, e⟩ := hmem i t
      obtain ⟨Φ, hΦ, hfΦ⟩ := hf a ha
      have hin : f '' O ∈ 𝓝 (L.band i t).proj := by
        rw [← e]
        refine mem_of_superset ?_ (image_mono (inter_subset_right (s := Φ.source) (t := O)))
        rw [hfΦ hΦ, (hfΦ.mono inter_subset_left).image_eq]
        exact Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ
          (inter_mem (Φ.open_source.mem_nhds hΦ) (hO.mem_nhds ha))
      filter_upwards [hin] with z hz using invFunOn_eq hz
    rw [← tangentMap_comp_at _ ((hf _ (invFunOn_mem (hmem i t))).mdifferentiableAt (by simp))
      ((hχ i t).mdifferentiableAt (by simp)), tangentMap, he.mfderiv_eq, he.self_of_nhds,
      mfderiv_id]
    rfl

namespace Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}

/-- Points of the boundary go to the boundary. -/
theorem mem_boundary_apply (h : W.IsSurgeryAlong W' τ σ ψ) {w : W.carrier}
    (hw : w ∈ (collarModel 2).boundary W.carrier) :
    ψ w ∈ (collarModel 2).boundary W'.carrier := by
  rw [W'.boundary_eq]
  rcases W.boundary_eq.subset hw with ⟨⟨x, s⟩, (rfl : s = 0), rfl⟩ | ⟨⟨y, s⟩, (rfl : s = 0), rfl⟩
  · exact .inl ⟨(x, 0), rfl, (h.comp_inCollar x).self_of_nhds.symm⟩
  · exact .inr ⟨(y, 0), rfl, (h.comp_outCollar y).self_of_nhds.symm⟩

/-- A framed link in the interior of a surgered bordism is isotopic to the image of a framed link
in the interior of the exterior of the tubes. -/
theorem exists_pulledLink (h : W.IsSurgeryAlong W' τ σ ψ)
    (L' : FramedLink (collarModel 2) W'.carrier)
    (hL' : ∀ i t, (collarModel 2).IsInteriorPoint (L'.band i t).proj) :
    ∃ (L : FramedLink (collarModel 2) W.carrier)
      (hψ : IsFramedLinkBand fun i t => tangentMap (collarModel 2) (collarModel 2) ψ (L.band i t)),
      (∀ i t, (collarModel 2).IsInteriorPoint (L.band i t).proj ∧
        (L.band i t).proj ∈ coresExterior τ) ∧
      L'.IsIsotopic ⟨L.numComponents, _, hψ⟩ := by
  have hg := h.gluing
  have := hg.link.finite
  -- a link without components needs nothing
  rcases isEmpty_or_nonempty (Fin L'.numComponents) with hn | ⟨⟨i₀⟩⟩
  · refine ⟨FramedLink.emptyLink _ _, FramedLink.isFramedLinkBand_elim0.map_at_injOn
      (fun i => i.elim0) (fun i => i.elim0), fun i => i.elim0, .rel _ _ (.of_band_eq
        (Equiv.equivOfIsEmpty _ (Fin 0)) (fun _ => false) fun i => isEmptyElim i)⟩
  -- the interior of the surgered bordism
  obtain ⟨Z, _, _, _, _, η, hη, hηe, hηr⟩ := exists_interiorManifold_of_equiv (collarModel 2)
    W'.carrier (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp))
  obtain ⟨z₀, -⟩ : (L'.band i₀ 0).proj ∈ range η := hηr ▸ hL' i₀ 0
  have : Nonempty Z := ⟨z₀⟩
  have hηi : ∀ z, Injective (mfderiv (𝓡 3) (collarModel 2) η z) := fun z =>
    ((hη z).mfderivToContinuousLinearEquiv (by simp)).injective
  -- the link read in the interior
  obtain ⟨b, hb, hbη⟩ := L'.exists_band_eq_of_injOn (I := 𝓡 3) isOpen_univ (fun z _ => hη z)
    hηe.injective.injOn (by
      rw [image_univ, hηr]
      rintro _ hx
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      exact hL' i t)
  set L₀ : FramedLink (𝓡 3) Z := ⟨L'.numComponents, b, hb⟩
  have e₀ : L₀.map hη.contMDiff hηe.injective hηi = L' := by
    show FramedLink.mk L'.numComponents
      (fun i t => tangentMap (𝓡 3) (collarModel 2) η (b i t)) _ = _
    simp only [(hbη _ _).2]
  -- the new cores read in the interior
  let c : ι → ℝ → W'.carrier := fun j t => σ j (Circle.exp (2 * Real.pi * t), 0)
  have hc : ∀ j, ContMDiff 𝓘(ℝ) (collarModel 2) ∞ (c j) := fun j =>
    (hg.newTube_isLocalDiffeomorph j).contMDiff.comp ((contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)
  have hcr : ∀ j t, c j t ∈ range η := fun j t => hηr ▸ h.range_newTube_subset j (mem_range_self _)
  choose k hk using hcr
  have hksm : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := fun j t =>
    (hη (k j t)).contMDiffAt_of_comp_o
      (hηe.isEmbedding.isInducing.continuous_iff.2 (by
        rw [show η ∘ k j = c j from funext (hk j)]
        exact (hc j).continuous)).continuousAt
      (by rw [show η ∘ k j = c j from funext (hk j)]; exact hc j t)
  have hcores : η ⁻¹' (⋃ j, coreCircle (σ j)) = ⋃ j, range (k j) := by
    ext z
    simp only [mem_preimage, mem_iUnion, coreCircle, mem_range]
    refine exists_congr fun j => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, (hk j t).symm.trans
      (congrArg η ht)⟩⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = u :=
      ⟨(u : ℂ).arg / (2 * Real.pi), by
        rw [mul_div_cancel₀ _ (by positivity)]
        exact Circle.exp_arg u⟩
    exact ⟨t, hηe.injective ((hk j t).trans hu)⟩
  have hclosed : IsClosed (⋃ j, coreCircle (σ j)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((hg.newTube_isOpenEmbedding j).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  -- the link leaves the cores
  obtain ⟨g, hgi, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves hksm
    (hclosed.preimage hηe.continuous) hcores.le (κ := Fin L₀.numComponents)
    (γ := fun i t => (L₀.band i t).proj)
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1)
    (fun i => (L₀.isFramedLinkBand.contMDiff_proj i).contMDiffOn)
    (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
  obtain ⟨D, hD⟩ := hgi.exists_diffeomorph
  have hgm : ∀ z, Injective (mfderiv (𝓡 3) (𝓡 3) g z) := fun z => hD ▸
    ((D.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).injective
  set L₁ := (L₀.map hgi.contMDiff hgi.bijective.1 hgm).map hη.contMDiff hηe.injective hηi
  have hiso : L'.IsIsotopic L₁ :=
    e₀ ▸ (hgi.isIsotopic_map L₀ hgm).map hη.contMDiff hηe.injective hηi
  -- pulled back by the gluing map
  have hCc : IsClosed (⋃ j, coreCircle (τ j)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((hg.link.tube j).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  set O := (collarModel 2).interior W.carrier ∩ coresExterior τ
  have hO : IsOpen O :=
    ((collarModel 2).isOpen_interior (n := ∞) (by simp)).inter hCc.isOpen_compl
  have hloc : ∀ w ∈ O, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ w := fun w hw => by
    have hb := PreservesOrientation.bijective
      (hg.orientation w fun i hi => hw.2 (mem_iUnion.2 ⟨i, hi⟩))
    exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hw.1
      ((hg.contMDiffOn.mdifferentiableOn (by simp) w hw.2).mdifferentiableAt
        (hCc.isOpen_compl.mem_nhds hw.2) |>.isInteriorPoint_of_surjective_mfderiv hb.2 hw.1)
      (hCc.isOpen_compl.mem_nhds hw.2) hg.contMDiffOn hb
  have himg : L₁.image ⊆ ψ '' O := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    have hper : (b i (Int.fract t)).proj = (b i t).proj := by
      rw [Int.fract, show t - ⌊t⌋ = t - ⌊t⌋ * 1 by ring, (hb.periodic i).sub_int_mul_eq]
    have hoff : η (g (b i t).proj) ∈ (⋃ j, coreCircle (σ j))ᶜ := fun hm =>
      disjoint_left.1 hdis ⟨_, .inr (mem_iUnion.2
        ⟨i, mem_image_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩), by
          show g (b i (Int.fract t)).proj = _
          rw [hper]⟩ hm
    obtain ⟨w, hw, e⟩ := hg.image_compl.ge hoff
    refine ⟨w, ⟨((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb' =>
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint (η (g (b i t).proj))).1
        (hηr ▸ mem_range_self (g (b i t).proj) :) (e ▸ h.mem_boundary_apply hb'), hw⟩, e⟩
  have : Nonempty W.carrier := (himg (L₁.proj_band_mem_image i₀ 0)).nonempty
  obtain ⟨b', hb', hbψ⟩ := L₁.exists_band_eq_of_injOn hO hloc
    (hg.injOn.mono inter_subset_right) himg
  refine ⟨⟨_, b', hb'⟩, ?_, fun i t => (hbψ i t).1, ?_⟩
  · simpa only [(hbψ _ _).2] using L₁.isFramedLinkBand
  · simpa only [(hbψ _ _).2] using hiso

end Bordism.IsSurgeryAlong

end Canon
