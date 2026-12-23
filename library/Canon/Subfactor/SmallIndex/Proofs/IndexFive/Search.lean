import Canon.Lemmas.SmallIndexSubfactors.Completeness.FiveDead
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Completeness

/-!
# Index five: the classification from the tables of the search

The filters of associativity and norm are sound at every offset and the five obstructions kill
the dead states, so tables of the search that close give the classification.

## Main results

* `SmallIndexSubfactors.seven_of_tables`: the classification from the tables.
-/

open Subfactor Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

/-- The classification at index five from tables of certificates for the weights and tables of
states that close the search behind two to five chain edges. -/
theorem seven_of_tables (table : ℕ → List (List LevelUnits × WeightCertificate))
    (hrun : ∀ r ∈ ([2, 3, 4, 5] : List ℕ), ∃ T, closesWith 5 (searchFilters 5001 1000)
      (runLeaf r (fun j => decide (j < r)) fun s => fiveDead (table r) r s || (decide (r < 4) &&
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
            HaveDualStandardInvariants P Q (N k) (M k)) :=
  seven_of_search (searchFilters 5001 1000) (fun r => fiveDead (table r) r)
    (fun _ _ _ _ _ L hst hd m _ => soundFrom_searchFilters hst
      (by rw [hd, Real.sq_sqrt (by norm_num)]; norm_num) m)
    (fun _ _ _ _ _ _ hst hd _ _ _ _ _ _ _ hm hmr hc hc' hn h hdead =>
      false_of_fiveDead hst hd hm hmr hc hc' hn h hdead)
    hrun

end SmallIndexSubfactors
