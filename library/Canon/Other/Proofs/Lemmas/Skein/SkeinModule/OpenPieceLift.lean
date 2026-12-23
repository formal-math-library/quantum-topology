import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# Links inside an open piece

A framed link that lies in the range of a smooth injective map with bijective differentials is the
image of a framed link, and a smooth family of framed links inside the range comes from an isotopy.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [Nonempty N]
  {j : N → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth injective map with bijective differentials has open range, and its inverse is smooth
there. -/
lemma isOpen_range_and_contMDiffOn_invFun (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) :
    IsOpen (range j) ∧ ContMDiffOn I J ∞ (invFun j) (range j) := by
  have he : invFun j = invFunOn j univ := funext fun z => by
    by_cases h : ∃ a, j a = z
    · refine hji ((invFun_eq h).trans (invFunOn_eq ?_).symm)
      exact h.imp fun a ha => ⟨mem_univ a, ha⟩
    · simp [invFun, invFunOn, h]
  have key := fun p => map_nhds_and_contMDiffAt_invFunOn isOpen_univ hj.contMDiffOn hji.injOn
    (mem_univ p) (hd p)
  refine ⟨(IsOpenMap.of_nhds_le fun p => (key p).1.ge).isOpen_range, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [he]
  exact (key p).2.contMDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- A smooth map into the framed points over the range of a smooth injective map with bijective
differentials lifts smoothly. -/
lemma contMDiff_tangentMap_invFun_of_range (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → TangentBundle I M} (hG : ContMDiff 𝓘(ℝ, P) I.tangent ∞ G)
    (hb : ∀ q, (G q).proj ∈ range j) :
    ContMDiff 𝓘(ℝ, P) J.tangent ∞ fun q => tangentMap I J (invFun j) (G q) := by
  obtain ⟨hU, hs⟩ := isOpen_range_and_contMDiffOn_invFun hj hji hd
  intro q
  have hw := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hV : IsOpen (Bundle.TotalSpace.proj ⁻¹' range j : Set (TangentBundle I M)) :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))
  refine ((hw.contMDiffAt (hV.mem_nhds (hb q))).comp q (hG q)).congr_of_eventuallyEq
    (.of_forall fun r => ?_)
  simp only [comp_apply, tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hU (hb r)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The lift of a framed point over the range maps to it. -/
lemma tangentMap_tangentMap_invFun (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) {v : TangentBundle I M} (hv : v.proj ∈ range j) :
    tangentMap J I j (tangentMap I J (invFun j) v) = v := by
  obtain ⟨hU, hs⟩ := isOpen_range_and_contMDiffOn_invFun hj hji hd
  have he : j ∘ invFun j =ᶠ[𝓝 v.proj] id := by
    filter_upwards [hU.mem_nhds hv] with z hz using invFun_eq hz
  rw [← tangentMap_comp_at _ (hj.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp)), tangentMap,
    he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A framed link inside the range of a smooth injective map with bijective differentials is the
image of a framed link. -/
theorem FramedLink.exists_map_eq_of_image_subset (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) (L : FramedLink I M) (hL : L.image ⊆ range j) :
    ∃ L' : FramedLink J N, L'.map hj hji (fun p => (hd p).injective) = L := by
  have hb : ∀ i t, (L.band i t).proj ∈ range j := fun i t => hL (L.proj_band_mem_image i t)
  have hmap := fun i t => tangentMap_tangentMap_invFun hj hji hd (hb i t)
  have hsm := fun i => contMDiff_tangentMap_invFun_of_range hj hji hd
    (L.isFramedLinkBand.smooth i) (hb i)
  refine ⟨⟨L.numComponents, fun i t => tangentMap I J (invFun j) (L.band i t),
    IsFramedLinkBand.of_map hsm hj hji (fun p => (hd p).injective) ?_⟩, ?_⟩
  · simp only [hmap]
    exact L.isFramedLinkBand
  · obtain ⟨n, b, hb'⟩ := L
    simp only [FramedLink.map]
    congr 1
    funext i t
    exact hmap i t

omit [FiniteDimensional ℝ E] in
/-- Two framed links whose images are the ends of a smooth family of framed links inside the range
are isotopic. -/
theorem FramedLink.isIsotopic_of_family_in_range [T2Space N] (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) {n : ℕ}
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : FramedLink.IsSmoothFamily Φ)
    (hr : ∀ i q, (Φ i q).proj ∈ range j) {L L' : FramedLink J N}
    (h₀ : tangentMap J I j '' L.support = (hΦ.member 0).support)
    (h₁ : tangentMap J I j '' L'.support = (hΦ.member 1).support) : L.IsIsotopic L' := by
  have hinj := injective_tangentMap hji fun p => (hd p).injective
  have hsm := fun i => contMDiff_tangentMap_invFun_of_range hj hji hd (hΦ.1 i) (hr i)
  have hmap := fun i q => tangentMap_tangentMap_invFun hj hji hd (hr i q)
  have hΨ : FramedLink.IsSmoothFamily fun i q => tangentMap I J (invFun j) (Φ i q) := by
    refine ⟨hsm, fun s => IsFramedLinkBand.of_map
      (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff) hj hji
      (fun p => (hd p).injective) ?_⟩
    simp only [hmap]
    exact hΦ.2 s
  have key : ∀ s, tangentMap J I j '' (hΨ.member s).support = (hΦ.member s).support := fun s => by
    simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp,
      comp_def, hmap]
  exact .trans _ _ _ (isIsotopic_of_support_eq (hinj.image_injective (h₀.trans (key 0).symm)))
    (.trans _ _ _ hΨ.isIsotopic
      (isIsotopic_of_support_eq (hinj.image_injective ((key 1).trans h₁.symm))))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth map into the range factors smoothly. -/
lemma exists_lift_map (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → M} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (hfr : range f ⊆ range j) :
    ∃ g : P → N, ContMDiff 𝓘(ℝ, P) J ∞ g ∧ j ∘ g = f := by
  obtain ⟨hU, hs⟩ := isOpen_range_and_contMDiffOn_invFun hj hji hd
  exact ⟨invFun j ∘ f, fun x => (hs.contMDiffAt (hU.mem_nhds (hfr ⟨x, rfl⟩))).comp x (hf x),
    funext fun x => invFun_eq (hfr ⟨x, rfl⟩)⟩

end Canon
