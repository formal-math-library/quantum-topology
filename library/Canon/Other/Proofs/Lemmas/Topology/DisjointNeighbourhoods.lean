import Mathlib.Topology.Separation.Hausdorff

/-!
# Disjoint neighbourhoods of finitely many compact sets

Finitely many pairwise disjoint compact sets of a Hausdorff space have pairwise disjoint open
neighbourhoods.

## Main results

* `Canon.exists_pairwise_disjoint_open`
-/

open Set

namespace Canon

/-- Finitely many pairwise disjoint compact sets of a Hausdorff space have pairwise disjoint open
neighbourhoods. -/
theorem exists_pairwise_disjoint_open {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i) ∧ K i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  classical
  have h : ∀ i j, ∃ P : Set X × Set X, IsOpen P.1 ∧ IsOpen P.2 ∧ K i ⊆ P.1 ∧ K j ⊆ P.2 ∧
      (i ≠ j → Disjoint P.1 P.2) := fun i j => by
    by_cases hij : i = j
    · exact ⟨(univ, univ), isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, absurd hij⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨(U, V), hU, hV, hKU, hKV, fun _ => hUV⟩
  choose P h1 h2 h3 h4 h5 using h
  refine ⟨fun i => ⋂ j, (P i j).1 ∩ (P j i).2,
    fun i => ⟨isOpen_iInter_of_finite fun j => (h1 i j).inter (h2 j i),
      subset_iInter fun j => subset_inter (h3 i j) (h4 j i)⟩, fun i j hij => ?_⟩
  exact (h5 i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

end Canon
