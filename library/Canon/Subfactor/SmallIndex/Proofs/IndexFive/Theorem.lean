import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.FiveCloses
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.FourCloses
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.ThreeCloses
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.TwoCloses
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Search
import Canon.Subfactor.SmallIndex.Statements

/-!
# Index five: the seven standard invariants

The four tables of the search close, so the classification at index five holds.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace Subfactor

universe u

/-- **Irreducible subfactors of index exactly five**: seven standard invariants other than the
Temperley–Lieb–Jones one, all from group–subgroup subfactors or their duals.

Route: the reduction to standard λ-lattices and to seven classes is
`SmallIndexSubfactors.seven_of_classification`. The survey's list of models is proved to be seven
different invariants by dimensions and centres of boxes
(`SmallIndexSubfactors.exists_groupModels`), where it cites Kodiyalam–Sunder and Izumi for the
equivalence of group–subgroup subfactors. Its odometer search, and the case of a branch at the
first depth, are `SmallIndexSubfactors.exists_shape_of_runs` and
`SmallIndexSubfactors.card_level_two_eq_four_or_two`: four tables closed in the kernel
(`SmallIndexSubfactors.closesWith_fiveStatesTwo` and the three like it) under filters by norm and
by associativity on the four-partite graph (`SmallIndexSubfactors.soundFrom_searchFilters`).
Departure: the further pairs that it excludes by connections and by formal codegrees fall here to
five obstructions (`SmallIndexSubfactors.false_of_fiveDead`): the triple point obstruction,
quadruple points with univalent branches, short spokes, stability and weight inequalities.
Departure: where it cites Izumi's theorem of Goldman type, uniqueness is proved from a commutative
algebra for the cyclic pair (`SmallIndexSubfactors.isomorphic_of_card_level_two_eq_four`), from
generators for the dihedral pair (`SmallIndexSubfactors.isomorphic_of_card_level_two_eq_two`) and
from rigidity of biunitary connections, under a condition that standardness puts on their
corner, for `ℤ/4 < AGL(1, 5)`
(`SmallIndexSubfactors.isomorphic_of_aglLeaf`), as for `A₄ < A₅` and `S₄ < S₅` and their duals
(`SmallIndexSubfactors.isomorphic_of_a5Leaf`, `SmallIndexSubfactors.isomorphic_of_s5Leaf`,
`SmallIndexSubfactors.isomorphic_of_a5DualLeaf`,
`SmallIndexSubfactors.isomorphic_of_s5DualLeaf`). -/
theorem seven_standardInvariants_index_five_proved :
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
  seven_of_tables
    (fun r => if r = 2 then fiveCertificatesTwo else if r = 3 then fiveCertificatesThree
      else if r = 4 then fiveCertificatesFour else fiveCertificatesFive)
    fun r hr => by
      fin_cases hr
      exacts [⟨_, closesWith_fiveStatesTwo⟩, ⟨_, closesWith_fiveStatesThree⟩,
        ⟨_, closesWith_fiveStatesFour⟩, ⟨_, closesWith_fiveStatesFive⟩]

end Subfactor
