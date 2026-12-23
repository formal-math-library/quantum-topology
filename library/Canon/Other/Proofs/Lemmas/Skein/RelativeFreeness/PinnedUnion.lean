import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.Pinned
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Pinned invariants on the links of a region

A pinned invariant, evaluated on the union of a fixed pinned link with the image of a link of a
manifold embedded over `U` away from it, is a linear function on the skein module of that
manifold.
-/

noncomputable section

open Set Filter Bundle Topology Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ ∞ N]
  {G : Type*} {p : M → G} {U : Set G} {K : Set (TangentBundle J M)} {R : Type*} [CommRing R]
  {A : Rˣ} {V : Type*} [AddCommGroup V] [Module R V] {o : ManifoldOrientation J M}
  {o₁ : ManifoldOrientation I₁ N} {g : FramedLink J M → V} {f : N → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] in
/-- Adding a link over `U` keeps a link pinned. -/
theorem IsPinned.union_map {L₀ : FramedLink J M} (h₀ : L₀.IsPinned p U K)
    (hf : ContMDiff I₁ J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I₁ J f x))
    (hU : range f ⊆ p ⁻¹' U) (hd : Disjoint L₀.image (range f)) (L : FramedLink I₁ N) :
    ((L.map hf hinj himm).union L₀ (L.disjoint_image_map hf hinj himm hd)).IsPinned p U K := by
  rw [IsPinned, ← h₀, support_union, support_map]
  ext a
  simp only [mem_ofPred_eq, mem_union]
  refine ⟨?_, fun h => ⟨.inr h.1, h.2⟩⟩
  rintro ⟨⟨b, -, rfl⟩ | h, ha⟩
  · exact absurd (hU ⟨b.proj, rfl⟩) ha
  · exact ⟨h, ha⟩

/-- A pinned invariant gives a linear function of the links of a manifold embedded over `U`, away
from a fixed pinned link that is added to them. -/
theorem IsPinnedSkeinInvariant.exists_linearMap_union (hg : IsPinnedSkeinInvariant o p U K A g)
    {L₀ : FramedLink J M} (h₀ : L₀.IsPinned p U K) (hf : ContMDiff I₁ J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o₁ o f) (hU : range f ⊆ p ⁻¹' U)
    (hd : Disjoint L₀.image (range f)) :
    ∃ h : SkeinModule o₁ R A →ₗ[R] V, ∀ L : FramedLink I₁ N,
      h (SkeinModule.mk o₁ R A L) = g ((L.map hf hinj ho.injective_mfderiv).union L₀
        (L.disjoint_image_map hf hinj ho.injective_mfderiv hd)) := by
  let u : FramedLink I₁ N → FramedLink J M := fun L =>
    (L.map hf hinj ho.injective_mfderiv).union L₀
      (L.disjoint_image_map hf hinj ho.injective_mfderiv hd)
  have hsupp : ∀ L, (u L).support = tangentMap I₁ J f '' L.support ∪ L₀.support := fun L => by
    rw [support_union, support_map]
  have hpin : ∀ L, (u L).IsPinned p U K := h₀.union_map hf hinj ho.injective_mfderiv hU hd
  have hC : Disjoint (TotalSpace.proj '' L₀.support) (range f) := hd
  have hrange : ∀ φ : EuclideanSpace ℝ (Fin 3) → N, range (f ∘ φ) ⊆ p ⁻¹' U := fun φ =>
    (range_comp_subset_range φ f).trans hU
  refine ⟨SkeinModule.lift (fun L => g (u L)) (fun L L' h => ?_) (fun L LA LB h => ?_)
    (fun L L' h => ?_), fun L => SkeinModule.lift_mk _ _ _ _ L⟩
  · obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
    refine hg.step _ _ (hpin L) ?_
    let Ψ : Fin (L.numComponents + L₀.numComponents) → ℝ × ℝ → TangentBundle J M :=
      Fin.append (fun i q => tangentMap I₁ J f (Φ i q)) fun i q => L₀.band i q.2
    have hΨ : ∀ a, (fun i t => Ψ i (a, t)) =
        Fin.append (fun i t => tangentMap I₁ J f (Φ i (a, t))) L₀.band := fun a => by
      funext i t
      induction i using Fin.addCases <;> simp [Ψ]
    have hfam : IsSmoothFamily Ψ := by
      refine ⟨fun i => ?_, fun a => hΨ a ▸ ((hb a).map hf hinj ho.injective_mfderiv).append
        L₀.isFramedLinkBand fun i j s t eq => hd.notMem_of_mem_left
          (L₀.proj_band_mem_image j t) ⟨(Φ i (a, s)).proj, eq⟩⟩
      induction i using Fin.addCases with
      | left i => simpa [Ψ] using! (hf.contMDiff_tangentMap (by simp)).comp (hs i)
      | right i => simpa [Ψ] using! (L₀.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
    have hl : ∀ (i : Fin L.numComponents) q,
        Ψ (Fin.castAdd _ i) q = tangentMap I₁ J f (Φ i q) := fun i q => by simp [Ψ]
    have hr : ∀ i q, Ψ (Fin.natAdd _ i) q = L₀.band i q.2 := fun i q => by simp [Ψ]
    refine ⟨Ψ, hfam, fun i t => ?_, ?_, fun i t => ?_⟩
    · refine Fin.addCases (fun (i : Fin L.numComponents) => ?_) (fun i => ?_) i
      · exact (hl i _).trans ((congrArg (tangentMap I₁ J f) (h0 i t)).trans
          (congrFun (Fin.append_left (fun i t => tangentMap I₁ J f (L.band i t)) L₀.band i) t).symm)
      · exact (hr i _).trans
          (congrFun (Fin.append_right (fun i t => tangentMap I₁ J f (L.band i t)) L₀.band i) t).symm
    · rw [hsupp]
      ext x
      simp only [support, IsSmoothFamily.member, mem_iUnion, mem_range, mem_union]
      constructor
      · rintro ⟨i, t, rfl⟩
        refine Fin.addCases (fun (i : Fin L.numComponents) => ?_) (fun i => ?_) i
        · refine .inl ⟨L'.band (e i) (if r i then -t else t), mem_iUnion.2 ⟨e i, _, rfl⟩, ?_⟩
          exact ((hl i _).trans (congrArg (tangentMap I₁ J f) (h1 i t))).symm
        · exact .inr ⟨i, t, (hr i (1, t)).symm⟩
      · rintro (⟨b, hb', rfl⟩ | ⟨i, t, rfl⟩)
        · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hb'
          obtain ⟨i, rfl⟩ := e.surjective j
          refine ⟨Fin.castAdd _ i, if r i then -t else t, (hl i _).trans ?_⟩
          cases hr : r i <;> simp [h1, hr]
        · exact ⟨Fin.natAdd _ i, t, hr i (1, t)⟩
    · refine Fin.addCases (fun (i : Fin L.numComponents) => ?_) (fun i => ?_) i
      · exact .inl fun a => hU ⟨(Φ i (a, t)).proj, (congrArg TotalSpace.proj (hl i _)).symm⟩
      · exact .inr (Eventually.of_forall fun t' a => (hr i _).trans
          (congrFun (Fin.append_right (fun i t => tangentMap I₁ J f (L.band i t)) L₀.band i)
            t').symm)
  · obtain ⟨φ, K', hφ, hL, hA, hB⟩ := h
    exact hg.triple (f ∘ φ) (tangentMap I₁ J f '' K' ∪ L₀.support) _ _ _ (hφ.comp hf hinj ho)
      (hrange φ) (hL.map_union hφ.2.1 hf hinj hC (hsupp L))
      (hA.map_union hφ.2.1 hf hinj hC (hsupp LA)) (hB.map_union hφ.2.1 hf hinj hC (hsupp LB))
      (hpin L)
  · obtain ⟨φ, hφ, h⟩ := h
    refine hg.circle (f ∘ φ) _ _ (hφ.comp hf hinj ho) (hrange φ) ?_ (hpin L)
    rw [hsupp]
    exact h.map_union hφ.2.1 hf hinj hC (hsupp L')

end Canon.FramedLink

end
