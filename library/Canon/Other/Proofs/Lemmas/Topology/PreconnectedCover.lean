import Mathlib.Topology.Connected.Clopen

/-!
# Connected sets in a finite union of disjoint closed sets
-/

open Set

/-- A preconnected set covered by finitely many disjoint closed sets lies in one of them. -/
theorem IsPreconnected.exists_subset_of_closed_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {K : Set X} {F : ι → Set X} (hK : IsPreconnected K) (hne : K.Nonempty)
    (hF : ∀ i, IsClosed (F i))
    (hd : Pairwise fun i j ↦ Disjoint (F i) (F j)) (hsub : K ⊆ ⋃ i, F i) : ∃ i, K ⊆ F i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, fun y hy ↦ ?_⟩
  by_contra hyi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  have hji : j ≠ i := fun h ↦ hyi (h ▸ hj)
  obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hK (F i)
    (⋃ k : {k // k ≠ i}, F k.1) (hF i) (isClosed_iUnion_of_finite fun k ↦ hF k.1)
    (fun w hw ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hw)
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))
    ⟨x, hx, hi⟩ ⟨y, hy, mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz₂
  exact Set.disjoint_left.1 (hd k.2.symm) hz₁ hk
