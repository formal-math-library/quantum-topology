import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains

/-!
# Chains pushed into a skeleton

A chain pushed into a skeleton of a finite CW complex that is null away from the points over the
centres of the top cells, with boundary in the skeleton below, is a chain of the skeleton below up
to a boundary.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {Y : Type} [TopologicalSpace Y] {n q : ℕ}

/-- A chain null away from all points sent to centres of `q`-cells is, pushed into the skeleton,
a chain of the skeleton below up to a boundary. -/
theorem exists_pushChain_sub_boundary_mem (φ : C(Y, X))
    (hφ : ∀ y, φ y ∈ (RelCWComplex.skeletonLT (univ : Set X) (q + 1 : ℕ) : Set X)) {P : Set Y}
    (hP : ∀ y (a : Cell X q), φ y = cellCenter q a → y ∈ P) {z : singularChains Y n}
    (hz : IsNullAway P z)
    (hd : (singularChainComplex X).d n (n - 1) (pushChain φ n z) ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (q : ℕ) : Set X) (n - 1)) :
    ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (q + 1 : ℕ) : Set X) (n + 1),
      pushChain φ n z - singularBoundary X n w ∈
        chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (q : ℕ) : Set X) n := by
  let S := skeletonOver (id : X → X) q
  let φ' : C(Y, S) := ⟨fun y => ⟨φ y, hφ y⟩, φ.continuous.subtype_mk _⟩
  have hmaps : MapsTo φ' Pᶜ (liftedCenters (id : X → X) q)ᶜ := fun y hy ⟨a, ha⟩ =>
    hy (hP y a ha.symm)
  obtain ⟨a, ha⟩ := hz.pushChain φ' hmaps
  have hι : pushChain (subtypeInclusion S) n (pushChain φ' n z) = pushChain φ n z := by
    rw [← pushChain_comp]
    rfl
  have hd' : (singularChainComplex _).d n (n - 1) (pushChain φ' n z - singularBoundary _ n a) ∈
      chainsWithin (Subtype.val ⁻¹'
        ((id : X → X) ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (q : ℕ) : Set X))) (n - 1) := by
    rcases n with - | n
    · simp
    · show singularBoundary _ n _ ∈ _
      rw [map_sub, singularBoundary_boundary, sub_zero]
      have h : pushChain (subtypeInclusion S) n (singularBoundary _ n (pushChain φ' (n + 1) z)) ∈
          chainsWithin ((id : X → X) ⁻¹'
            (RelCWComplex.skeletonLT (univ : Set X) (q : ℕ) : Set X)) n := by
        rw [pushChain_singularBoundary, hι]
        exact hd
      have := chainRestriction_mem_preimage (U := S) h
      rwa [chainRestriction_pushChain] at this
  obtain ⟨w, hw⟩ := exists_sub_boundary_mem_of_mem_compl isCoveringMap_id ha hd'
  refine ⟨pushChain (subtypeInclusion S) (n + 1) (a + w), pushChain_mem _ (fun y => y.2) _, ?_⟩
  have := pushChain_mem_chainsWithin (subtypeInclusion S) (fun y hy => hy) hw
    (B := (RelCWComplex.skeletonLT (univ : Set X) (q : ℕ) : Set X))
  simp only [map_sub, map_add, ← pushChain_singularBoundary, hι] at this ⊢
  rwa [sub_add_eq_sub_sub]

end Canon

end
