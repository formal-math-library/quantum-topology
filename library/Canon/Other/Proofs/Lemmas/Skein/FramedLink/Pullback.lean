import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# Links in the range of an equidimensional embedding

An injective smooth map of boundaryless manifolds with bijective differentials is an open
embedding with smooth inverse, so every framed link in its range is the image of a framed link.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N}

/-- A link in the range of an injective smooth map with bijective differentials is the image of a
link. -/
theorem FramedLink.exists_map_eq (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (hbij : ∀ x, Bijective (mfderiv I J f x)) (L : FramedLink J N) (hL : L.image ⊆ range f) :
    ∃ L' : FramedLink I M, L'.map hf hinj (fun x => (hbij x).1) = L := by
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨n, b, hb⟩ := L
    obtain rfl : n = 0 := by
      by_contra h
      obtain ⟨y, -⟩ := hL (FramedLink.mem_image.2 ⟨⟨0, Nat.pos_of_ne_zero h⟩, 0, rfl⟩)
      exact hM.false y
    refine ⟨⟨0, fun i => i.elim0, FramedLink.isFramedLinkBand_elim0⟩, ?_⟩
    simp only [FramedLink.map]
    congr 1
    exact funext fun i => i.elim0
  have hloc : ∀ z ∈ range f, range f ∈ 𝓝 z ∧ ContMDiffAt J I ∞ (invFun f) z := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ :=
      map_nhds_and_contMDiffAt_invFunOn isOpen_univ hf.contMDiffOn hinj.injOn (mem_univ x) (hbij x)
    refine ⟨h1 ▸ Filter.range_mem_map, ?_⟩
    have he : invFun f =ᶠ[𝓝 (f x)] invFunOn f univ := by
      filter_upwards [h1 ▸ Filter.range_mem_map] with z hz
      obtain ⟨a, rfl⟩ := hz
      rw [leftInverse_invFun hinj a]
      exact hinj (invFunOn_eq ⟨a, mem_univ a, rfl⟩).symm
    exact h2.congr_of_eventuallyEq he
  have hV : IsOpen (range f) := isOpen_iff_mem_nhds.2 fun z hz => (hloc z hz).1
  have hs : ContMDiffOn J I ∞ (invFun f) (range f) := fun z hz => (hloc z hz).2.contMDiffWithinAt
  have hmem : ∀ i t, (L.band i t).proj ∈ range f := fun i t =>
    hL (L.proj_band_mem_image i t)
  have hback : ∀ p : TangentBundle J N, p.proj ∈ range f →
      tangentMap I J f (tangentMap J I (invFun f) p) = p := by
    intro p hp
    have he : f ∘ invFun f =ᶠ[𝓝 p.proj] id := by
      filter_upwards [hV.mem_nhds hp] with z hz
      exact invFun_eq hz
    rw [← tangentMap_comp_at p (hf.mdifferentiableAt (by simp))
      (((hloc _ hp).2).mdifferentiableAt (by simp)), tangentMap, he.mfderiv_eq, he.self_of_nhds,
      mfderiv_id]
    rfl
  have hsm : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => tangentMap J I (invFun f) (L.band i t) := by
    intro i t
    have hw := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hV.uniqueMDiffOn
    have hO : IsOpen (Bundle.TotalSpace.proj ⁻¹' range f : Set (TangentBundle J N)) :=
      hV.preimage (FiberBundle.continuous_proj E' (TangentSpace J : N → Type _))
    refine ((hw.contMDiffAt (hO.mem_nhds (hmem i t))).comp t
      (L.isFramedLinkBand.smooth i t)).congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp only [comp_apply, tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hV (hmem i u)]
  refine ⟨⟨L.numComponents, fun i t => tangentMap J I (invFun f) (L.band i t),
    IsFramedLinkBand.of_map hsm hf hinj (fun x => (hbij x).1) ?_⟩, ?_⟩
  · have he : (fun i t => tangentMap I J f (tangentMap J I (invFun f) (L.band i t))) = L.band :=
      funext fun i => funext fun t => hback _ (hmem i t)
    rw [he]
    exact L.isFramedLinkBand
  · obtain ⟨n, b, hb⟩ := L
    simp only [FramedLink.map]
    congr 1
    exact funext fun i => funext fun t => hback _ (hmem i t)

end Canon
