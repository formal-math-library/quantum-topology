import Canon.Lemmas.SmallIndexSubfactors.Completeness.AffineLeaf
import Canon.Lemmas.SmallIndexSubfactors.Completeness.Cover
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CyclicClass
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeaves
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.TwoBranches
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Models

/-!
# Index five: completeness from the search

The seven classes are the two of supertransitivity one, given by the number of vertices of depth
`2`, and five given by the shapes that the search leaves at offset `0`: that of `AGL(1, 5)` and
those of `A₄ < A₅`, `S₄ < S₅` and their duals. Filters sound for the matching of duality, the
obstructions and runs of the search give the classification.

## Main results

* `SmallIndexSubfactors.seven_of_search`: the classification from these.
-/

open Subfactor Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

/-- The classification at index five from filters that are sound for the matching of duality,
impossible states and tables of the search that close on the five shapes of supertransitivity at
least two. -/
theorem seven_of_search (F : StateFilters)
    (dead : ℕ → List LevelUnits → Bool)
    (hfilters : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) (hst : L.IsStandard), L.modulus = √5 →
        ∀ m, Even m → F.SoundFrom (depthMatching L hst) m)
    (hdead : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) (hst : L.IsStandard), L.modulus = √5 →
        ∀ m r c c' lv lv' s, Even m → (m = 0 ∨ 4 ≤ r) →
          L.wgraph.IsChainOf (m + r + 1) c → L.dual.wgraph.IsChainOf (m + r + 1) c' →
          ¬ L.wgraph.IsChain (m + r + 2) → IsTruncationFrom (depthMatching L hst) m lv lv' s →
          dead r s = true → False)
    (hrun : ∀ r ∈ ([2, 3, 4, 5] : List ℕ), ∃ T, closesWith 5 F
      (runLeaf r (fun j => decide (j < r)) fun s => dead r s || (decide (r < 4) &&
        (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s)))
      (chainState r :: T) = true) :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → IsIrreducible P Q →
        VonNeumannAlgebra.jonesIndex P Q = 5 →
        IsTemperleyLiebJones P Q ∨ ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      ∀ k, ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactor P Q 5 ∧
          (HaveIsomorphicStandardInvariants (N k) (M k) P Q ∨
            HaveDualStandardInvariants P Q (N k) (M k)) := by
  refine seven_of_classification (fun i 𝔄 _ _ _ _ L => Fin.cases ((L.wgraph.level 2).card = 4)
    (Fin.cases ((L.wgraph.level 2).card = 2) fun j => ∃ hst : L.IsStandard,
      ∃ lv lv' s, IsTruncationFrom (depthMatching L hst) 0 lv lv' s ∧
        ![aglLeaf, a5Leaf, a5DualLeaf, s5Leaf, s5DualLeaf] j s = true) i) ?_ ?_ exists_groupModels
  · intro 𝔄 _ _ _ _ L hst _ hd hT
    rcases exists_shape_of_runs hst hd hT (depthMatching L hst) (hfilters 𝔄 L hst hd)
      (hdead 𝔄 L hst hd) hrun with h | h | ⟨lv, lv', s, hs, h⟩
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · simp only [Bool.or_eq_true] at h
      rcases h with (((h | h) | h) | h) | h
      · exact ⟨2, hst, lv, lv', s, hs, h⟩
      · exact ⟨3, hst, lv, lv', s, hs, h⟩
      · exact ⟨4, hst, lv, lv', s, hs, h⟩
      · exact ⟨5, hst, lv, lv', s, hs, h⟩
      · exact ⟨6, hst, lv, lv', s, hs, h⟩
  · intro i 𝔄 𝔅 _ _ _ _ _ _ _ _ L L' hst hst' _ _ hd hd' h h'
    induction i using Fin.cases with
    | zero => exact isomorphic_of_card_level_two_eq_four hst hst' hd hd' h h'
    | succ i =>
      induction i using Fin.cases with
      | zero => exact isomorphic_of_card_level_two_eq_two hst hst' hd hd' h h'
      | succ j =>
        simp only [Fin.cases_succ] at h h'
        obtain ⟨_, lv, lv', s, hs, hj⟩ := h
        obtain ⟨_, ll, ll', s', hs', hj'⟩ := h'
        fin_cases j
        · exact isomorphic_of_aglLeaf hst hst' hs hs' hj hj'
        · exact isomorphic_of_a5Leaf hst hst' hd hd' hs hs' hj hj'
        · exact isomorphic_of_a5DualLeaf hst hst' hd hd' hs hs' hj hj'
        · exact isomorphic_of_s5Leaf hst hst' hd hd' hs hs' hj hj'
        · exact isomorphic_of_s5DualLeaf hst hst' hd hd' hs hs' hj hj'

end SmallIndexSubfactors
