import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Families supported in finitely many disjoint pieces

Self-maps of a vector space supported in compact sets, carried into a manifold along open
embeddings that send those sets to disjoint images, combine to one family of injective immersions
of the manifold.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Compactly supported families in disjoint embedded pieces combine to a family of injective
immersions, which acts by the given family in each piece and fixes everything else. -/
theorem exists_supported_family {ι : Type*} [Finite ι] (φ : ι → V → M)
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, V) I ∞ (φ i)) (hemb : ∀ i, Topology.IsOpenEmbedding (φ i))
    (hbij : ∀ i q, Bijective (mfderiv 𝓘(ℝ, V) I (φ i) q)) (g : ι → ℝ → V → V)
    (hg : ∀ i, ContDiff ℝ ∞ fun p : ℝ × V => g i p.1 p.2) (C : ι → Set V)
    (hC : ∀ i, IsCompact (C i)) (hgC : ∀ i s q, q ∉ C i → g i s q = q)
    (hinj : ∀ i s, Injective (g i s)) (himm : ∀ i s q, Injective (fderiv ℝ (g i s) q))
    (hd : Pairwise fun i j => Disjoint (φ i '' C i) (φ j '' C j)) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧
      (∀ s i, ∀ q ∈ C i, k s (φ i q) = φ i (g i s q)) ∧
      ∀ s x, (∀ i, x ∉ φ i '' C i) → k s x = x := by
  classical
  set k : ℝ → M → M := fun s x =>
    if h : ∃ i, x ∈ φ i '' C i then extendById (φ h.choose) (g h.choose s) x else x with hk
  have hmem : ∀ {i j x}, x ∈ φ i '' C i → x ∈ φ j '' C j → i = j := fun {i j x} hi hj => by
    by_contra hne
    exact (hd hne).le_bot ⟨hi, hj⟩
  have hin : ∀ {i s x}, x ∈ φ i '' C i → k s x = extendById (φ i) (g i s) x := fun {i s x} hx => by
    have h : ∃ j, x ∈ φ j '' C j := ⟨i, hx⟩
    simp only [hk, dif_pos h]
    rw [hmem h.choose_spec hx]
  have hout : ∀ {s x}, (∀ i, x ∉ φ i '' C i) → k s x = x := fun {s x} hx => by
    simp only [hk, dif_neg (not_exists.2 hx)]
  have hmaps : ∀ i s, ∀ q ∈ C i, g i s q ∈ C i := fun i s q hq => by
    by_contra hne
    refine hne ?_
    rw [show g i s q = q from hinj i s (hgC i s _ hne)]
    exact hq
  set O : ι → Set M := fun i => (⋃ j ∈ ({i}ᶜ : Set ι), φ j '' C j)ᶜ
  have hO : ∀ i, IsOpen (O i) := fun i => ((toFinite _).isClosed_biUnion fun j _ =>
    ((hC j).image (hemb j).continuous).isClosed).isOpen_compl
  have hlocal : ∀ i s, ∀ x ∈ O i, k s x = extendById (φ i) (g i s) x := fun i s x hx => by
    by_cases h : x ∈ φ i '' C i
    · exact hin h
    rw [hout fun j hj => ?_, extendById_of_notMem (hemb i) (hgC i) h]
    rcases eq_or_ne j i with rfl | hne
    · exact h hj
    · exact hx (mem_iUnion₂.2 ⟨j, hne, hj⟩)
  have hclosed : IsClosed (⋃ j, φ j '' C j) :=
    isClosed_iUnion_of_finite fun j => ((hC j).image (hemb j).continuous).isClosed
  have hsmooth : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => k p.1 p.2 := by
    rintro ⟨s, x⟩
    by_cases h : ∃ i, x ∈ φ i '' C i
    · obtain ⟨i, hi⟩ := h
      have hxO : x ∈ O i := fun hx => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
        exact hj (hmem hxj hi)
      refine (contMDiff_extendById (hφ i) (hemb i) (hbij i) (hg i) (hC i) (hgC i)
        (s, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem ((hO i).mem_nhds hxO)] with p hp
      exact hlocal i p.1 p.2 hp
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem (hclosed.isOpen_compl.mem_nhds
        (show x ∉ ⋃ j, φ j '' C j by simpa using h))] with p hp
      exact hout fun j hj => hp (mem_iUnion.2 ⟨j, hj⟩)
  refine ⟨k, hsmooth, fun s x y hxy => ?_, fun s x => ?_, fun s i q hq => ?_, fun s x => hout⟩
  · by_cases hx : ∃ i, x ∈ φ i '' C i <;> by_cases hy : ∃ i, y ∈ φ i '' C i
    · obtain ⟨i, q, hq, rfl⟩ := hx
      obtain ⟨j, p, hp, rfl⟩ := hy
      rw [hin ⟨q, hq, rfl⟩, hin ⟨p, hp, rfl⟩, extendById_apply (hemb i).injective,
        extendById_apply (hemb j).injective] at hxy
      obtain rfl := hmem (i := i) (j := j) ⟨_, hmaps i s q hq, rfl⟩
        (hxy ▸ ⟨_, hmaps j s p hp, rfl⟩)
      rw [hinj i s ((hemb i).injective hxy)]
    · obtain ⟨i, q, hq, rfl⟩ := hx
      rw [hin ⟨q, hq, rfl⟩, hout (not_exists.1 hy), extendById_apply (hemb i).injective] at hxy
      exact absurd ⟨i, _, hmaps i s q hq, hxy⟩ hy
    · obtain ⟨j, p, hp, rfl⟩ := hy
      rw [hin ⟨p, hp, rfl⟩, hout (not_exists.1 hx), extendById_apply (hemb j).injective] at hxy
      exact absurd ⟨j, _, hmaps j s p hp, hxy.symm⟩ hx
    · rwa [hout (not_exists.1 hx), hout (not_exists.1 hy)] at hxy
  · by_cases h : ∃ i, x ∈ φ i '' C i
    · obtain ⟨i, hi⟩ := h
      have he : k s =ᶠ[𝓝 x] extendById (φ i) (g i s) :=
        eventually_of_mem ((hO i).mem_nhds fun hx => by
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          exact hj (hmem hxj hi)) (hlocal i s)
      rw [he.mfderiv_eq]
      exact injective_mfderiv_extendById (hφ i) (hemb i) (hbij i) (hg i) (hC i) (hgC i) (himm i)
        s x
    · have he : k s =ᶠ[𝓝 x] id :=
        eventually_of_mem (hclosed.isOpen_compl.mem_nhds
          (show x ∉ ⋃ j, φ j '' C j by simpa using h))
          fun y hy => hout fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)
      rw [he.mfderiv_eq, mfderiv_id]
      exact injective_id
  · rw [hin ⟨q, hq, rfl⟩, extendById_apply (hemb i).injective]

end Canon
