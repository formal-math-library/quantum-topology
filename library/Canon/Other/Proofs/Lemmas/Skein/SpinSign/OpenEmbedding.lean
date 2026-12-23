import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootAtlas

/-!
# Spin signs under embeddings of the same dimension

A root atlas of the image of a framed link under an embedding with bijective differentials pulls
back to a root atlas of the link with as many flips, so the spin signs of the image are among
those of the link.
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {f : M → N}

/-- A root chart pulled back along a continuous map. -/
def RootChart.comap (c : RootChart N) (f : C(M, N)) : RootChart M :=
  ⟨c.domain.comap f, c.fn ∘ f, c.root ∘ f⟩

/-- The spin signs of the image of a link under an embedding with bijective differentials are
spin signs of the link. -/
theorem spinSigns_map_subset (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (hbij : ∀ x, Bijective (mfderiv I J f x)) (L : FramedLink I M) :
    spinSigns (L.map hf he.injective fun x => (hbij x).1) ⊆ spinSigns L := by
  classical
  set L' := L.map hf he.injective fun x => (hbij x).1
  have himg : L'.image = f '' L.image := L.image_map hf he.injective _
  have hmem : ∀ x, f x ∈ L'.image ↔ x ∈ L.image := fun x => by
    rw [himg, he.injective.mem_set_image]
  let F : C(M, N) := ⟨f, he.continuous⟩
  rintro _ ⟨A, P, hA, hP, rfl⟩
  have hslope : ∀ c ∈ A, ∀ z ∈ (c.comap F).domain, ∀ v,
      (c.comap F).slope I z v = c.slope J (f z) (mfderiv I J f z v) := fun c hc z hz v => by
    have hc' : MDifferentiableAt J 𝓘(ℝ, ℂ) c.fn (f z) :=
      ((hA.isRootChart c hc).contMDiffOn.contMDiffAt
        (c.domain.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    exact DFunLike.congr_fun (mfderiv_comp z hc' (hf.mdifferentiableAt (by simp))) v
  have hlim : ∀ z, Tendsto f (𝓝[L.image \ {z}] z) (𝓝[L'.image \ {f z}] f z) ∧
      map f (𝓝[L.image \ {z}] z) = 𝓝[L'.image \ {f z}] f z := fun z => by
    have h : map f (𝓝[L.image \ {z}] z) = 𝓝[L'.image \ {f z}] f z := by
      rw [he.map_nhdsWithin_eq, image_sdiff he.injective, image_singleton, himg]
    exact ⟨h.le, h⟩
  refine ⟨(fun c => RootChart.comap c F) '' A, P.preimage f he.injective.injOn,
    ⟨?_, fun z => ?_, ?_⟩, ⟨?_, ?_, ?_⟩, congrArg _ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have h := hA.isRootChart c hc
    refine ⟨h.contMDiffOn.comp (hf.of_le (by simp)).contMDiffOn fun z hz => hz,
      fun z hz => (h.fn_eq_zero_iff (f z) hz).trans (hmem z), fun z hz hzL w => ?_,
      fun z hz hzL => h.root_sq (f z) hz (mt (hmem z).1 hzL), fun p hp hpz => ?_⟩
    · obtain ⟨v, hv⟩ := h.surjective (f z) hz ((hmem z).2 hzL) w
      obtain ⟨u, hu⟩ := (hbij z).2 v
      refine ⟨u, (hslope c hc z hz u).trans ?_⟩; rw [hu, hv]
    · refine (congrArg (fun w => _ = direction w) (hslope c hc p.proj hpz p.2)).mpr ?_
      exact h.root_sq_framing (tangentMap I J f p)
        (by rw [FramedLink.support_map]; exact mem_image_of_mem _ hp) hpz
  · obtain ⟨c, hc, hz⟩ := hA.exists_mem (f z)
    exact ⟨_, mem_image_of_mem _ hc, hz⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ z hz hz'
    obtain ⟨Q, hodd, hlift, hQ⟩ := hA.isCompatible c hc c' hc' (f z) hz hz'
    refine ⟨Q, hodd, fun hzL v hv b hb => ?_, hQ.comp (he.continuous.tendsto z)⟩
    rw [hslope c' hc' z hz'] at hv hb
    rw [hslope c hc z hz]
    exact hlift ((hmem z).2 hzL) _ hv b hb
  · exact fun z hz => (hmem z).1 (hP.subset (Finset.mem_preimage.1 hz))
  · rintro _ ⟨c, hc, rfl⟩ z hz hzL hzP
    exact (hP.continuousWithinAt c hc (f z) hz ((hmem z).2 hzL)
      (mt Finset.mem_preimage.2 hzP)).comp he.continuous.continuousWithinAt
        fun x hx => (hmem x).2 hx
  · rintro _ ⟨c, hc, rfl⟩ z hz hzP b hb
    refine hP.not_tendsto c hc (f z) hz (Finset.mem_preimage.1 hzP) b ?_
    rw [← (hlim z).2, tendsto_map'_iff]
    exact hb
  · refine (Finset.card_bij (fun x _ => f x) (fun x hx => Finset.mem_preimage.1 hx)
      (fun x _ y _ h => he.injective h) fun y hy => ?_).symm
    obtain ⟨x, -, rfl⟩ : y ∈ f '' L.image := himg ▸ hP.subset hy
    exact ⟨x, Finset.mem_preimage.2 hy, rfl⟩

end Canon.Skein
