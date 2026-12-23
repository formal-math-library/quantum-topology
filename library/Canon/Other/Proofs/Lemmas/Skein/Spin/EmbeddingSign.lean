import Canon.Other.Proofs.Lemmas.Skein.Spin.CrossingChart
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Signs pulled back along embeddings

A sign of framed links that flips at Kauffman triples flips at the smoothings in every embedded
cube, and one that trivial circles keep is kept by a circle in every embedded cube, positive or
not. So both properties pull back along smooth injective immersions, whatever the orientations.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Module

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [FiniteDimensional ℝ E] in
private lemma agreesWith_mirror (hsm : ContMDiff (𝓡 3) I ∞ φ) {K : Set (TangentBundle I M)}
    {S S' : Set (EuclideanSpace ℝ (Fin 3))} (hS : mirror '' S = S') {L : FramedLink I M}
    (h : AgreesWith φ K S' L) : AgreesWith (φ ∘ mirror) K S L := by
  have hv : mirror vertical = vertical := by ext i; fin_cases i <;> simp [vertical]
  have himg : (φ ∘ mirror) '' modelBox = φ '' modelBox := by
    conv_lhs => rw [image_comp, ← mirror_preimage_modelBox, image_preimage_eq _ mirror.surjective]
  exact ⟨himg ▸ h.1, by rw [localPiece_comp hsm mirror hv mirror_preimage_modelBox, hS]; exact h.2⟩

private lemma mirror_mirror (p : EuclideanSpace ℝ (Fin 3)) : mirror (mirror p) = p := by
  ext i
  fin_cases i <;> simp [mirror_apply_o]

private lemma mirror_image_eq {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ S, mirror p ∈ S) : mirror '' S = S :=
  Subset.antisymm (image_subset_iff.2 h) fun p hp => ⟨mirror p, h p hp, mirror_mirror p⟩

/-- A flip sign flips at both smoothings of a crossing in any embedded cube. -/
theorem IsFlipSign.of_agreesWith {ε : FramedLink I M → ℤˣ} (hε : IsFlipSign o ε)
    (hE : finrank ℝ E = 3) (hsm : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) {K : Set (TangentBundle I M)}
    {L LA LB : FramedLink I M} (hL : AgreesWith φ K crossingModel L)
    (hA : AgreesWith φ K smoothingModelA LA) (hB : AgreesWith φ K smoothingModelB LB) :
    ε LA = -ε L ∧ ε LB = -ε L := by
  rcases isPositiveEmbedding_or_mirror (o := o) hE hsm hinj himm with hp | hp
  · exact hε.flip ⟨φ, K, hp, hL, hA, hB⟩
  · have hBA : mirror '' smoothingModelA = smoothingModelB := by
      rw [← mirror_image_smoothingModelB, image_image]
      simp only [mirror_mirror, image_id']
    have hC : mirror '' crossingModel = crossingModel := by
      conv_lhs => rw [← mirror_preimage_crossingModel]
      exact image_preimage_eq _ mirror.surjective
    exact (hε.flip ⟨_, K, hp, agreesWith_mirror hsm hC hL, agreesWith_mirror hsm hBA hB,
      agreesWith_mirror hsm mirror_image_smoothingModelB hA⟩).symm

/-- A sign that trivial circles keep is kept by a circle in any embedded cube. -/
theorem eq_of_agreesWith_unknot {X : Type*} {e : FramedLink I M → X}
    (hcirc : ∀ L L', IsTrivialCircleExtension o L L' → e L' = e L)
    (hE : finrank ℝ E = 3) (hsm : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) {L L' : FramedLink I M}
    (h : AgreesWith φ L.support unknotModel L') : e L' = e L := by
  rcases isPositiveEmbedding_or_mirror (o := o) hE hsm hinj himm with hp | hp
  · exact hcirc L L' ⟨φ, hp, h⟩
  · refine hcirc L L' ⟨_, hp, agreesWith_mirror hsm (mirror_image_eq ?_) h⟩
    intro p hp
    simp only [unknotModel, mem_ofPred_eq, mirror_apply_o] at hp ⊢
    simpa [add_comm] using hp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {o' : ManifoldOrientation J N}
  {f : M → N}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
private lemma immersion_comp (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hφi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hf : ContMDiff I J ∞ f)
    (hd : ∀ x, Injective (mfderiv I J f x)) (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (mfderiv (𝓡 3) J (f ∘ φ) p) := by
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
  exact (hd _).comp (hφi p)

/-- A flip sign pulls back along a smooth injective immersion, whatever the orientations. -/
theorem IsFlipSign.comap [T2Space N] {ε : FramedLink J N → ℤˣ} (hε : IsFlipSign o' ε)
    (hE : finrank ℝ E' = 3)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (hd : ∀ x, Injective (mfderiv I J f x)) :
    IsFlipSign o fun L => ε (L.map hf hinj hd) := by
  refine ⟨fun h => hε.isotopic (h.map hf hinj hd), ?_, fun L L' h => ?_⟩
  · rintro L LA LB ⟨φ, K, hφ, hL, hA, hB⟩
    have hsm := hφ.2.1
    exact hε.of_agreesWith hE (hf.comp hsm) (hinj.comp hφ.1.injective)
      (immersion_comp hsm hφ.isOrientationPreserving.injective_mfderiv hf hd)
      (hL.map_union hsm hf hinj (C := ∅) (by simp) (by rw [FramedLink.support_map, union_empty]))
      (hA.map_union hsm hf hinj (C := ∅) (by simp) (by rw [FramedLink.support_map, union_empty]))
      (hB.map_union hsm hf hinj (C := ∅) (by simp) (by rw [FramedLink.support_map, union_empty]))
  · have hd' : Disjoint (L.map hf hinj hd).image (L'.map hf hinj hd).image := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact (Set.disjoint_image_iff hinj).2 h
    refine (hε.isotopic (FramedLink.isIsotopic_of_support_eq
      (L' := (L.map hf hinj hd).union (L'.map hf hinj hd) hd') ?_)).trans (hε.union _ _ hd')
    simp only [FramedLink.support_map, FramedLink.support_union, image_union]

/-- A sign that trivial circles keep still does after pulling back. -/
theorem comap_trivialCircle {X : Type*} {e : FramedLink J N → X}
    (hcirc : ∀ L L', IsTrivialCircleExtension o' L L' → e L' = e L) (hE : finrank ℝ E' = 3)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (hd : ∀ x, Injective (mfderiv I J f x))
    (L L' : FramedLink I M) (h : IsTrivialCircleExtension o L L') :
    e (L'.map hf hinj hd) = e (L.map hf hinj hd) := by
  obtain ⟨φ, hφ, hL⟩ := h
  refine eq_of_agreesWith_unknot hcirc hE (hf.comp hφ.2.1) (hinj.comp hφ.1.injective)
    (immersion_comp hφ.2.1 hφ.isOrientationPreserving.injective_mfderiv hf hd) ?_
  have := hL.map_union hφ.2.1 hf hinj (C := ∅) (by simp)
    (L' := L'.map hf hinj hd) (by rw [FramedLink.support_map, union_empty])
  rwa [union_empty, ← FramedLink.support_map L hf hinj hd] at this

end Canon.Skein

end
