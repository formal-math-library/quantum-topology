import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.FourCloses
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.ThreeCloses
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.TwoCloses
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Composite
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Models
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ResidualSettled
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ThirdQuotientRigid
import Canon.Subfactor.SmallIndex.Statements

/-!
# Index in `(5, 21/4]`: fifteen standard invariants

The classification of the standard invariants of subfactors of index in `(5, 21 / 4]`.

## Main results

* `Subfactor.fifteen_standardInvariants_index_five_to_five_quarter_proved`
-/

open FarTopology.Subfactor (HasLeaf IsFreeRealised composite_class exists_fifteen_models
  exists_shape_of_settles fifteen_of_classes flipQuotientLeaf isomorphic_of_flipQuotientLeaf
  thirdQuotientLeaf isomorphic_of_thirdQuotientLeaf settles_fiveQuarterResidual
  compositeFinalThree_all_thirdQuotientLeaf)

universe u

namespace Subfactor

/-- **Index in `(5, 21/4]`: fifteen standard invariants** besides those with principal graph `A∞`
or `A∞^(1)`.

Route: Theorem A of Afzaly–Morrison–Penneys, on λ-lattices.
`FarTopology.Subfactor.fifteen_of_classes` puts the models and the bound of fifteen classes
together. A reducible inclusion has graph `A∞^(1)`, by its two corners of unequal trace
(`SmallIndexSubfactors.isPrincipalGraph_dynkinAInftyInfty_of_not_isIrreducible`), where the paper
perturbs to index four and cites Pimsner and Popa.
Supertransitivity one (`FarTopology.Subfactor.card_one_or_suTwoFive_or_composite`), where it cites
Liu, Morrison and Penneys: two heavy branches give `su(2)` at level five
(`FarTopology.Subfactor.isomorphic_of_hasHeavyPair`), and a single invertible vertex gives an
intermediate factor, the composites of `A₃` and `A₄`.
Composites (`FarTopology.Subfactor.composite_class`), where it cites Bisch–Haagerup and Liu: the
words in the two bimodules coincide first at most at length three or never
(`FarTopology.Subfactor.exists_wordData_finrank_alg`); without a coincidence the invariant is that
of the free composition (`FarTopology.Subfactor.exists_isFreeComposition_dual_of_noCoincidence`),
and a coincidence fixes the dimensions, hence the graphs
(`FarTopology.Subfactor.exists_truncation_of_dimsTwo` and its two companions).
Supertransitivity two and more (`FarTopology.Subfactor.exists_shape_of_settles`): the enumeration
by orderly generation is replaced by tables of states from two, three and four chain edges,
closed in the kernel under filters by norm and by associativity, the states from five edges being
read off those from three, and the stopping states are settled one by one
(`FarTopology.Subfactor.settles_fiveQuarterResidual`).
Uniqueness for each pair of graphs (`FarTopology.Subfactor.HasLeaf.isomorphic`):
`FarTopology.Subfactor.isomorphic_of_flipQuotientLeaf` and
`FarTopology.Subfactor.isomorphic_of_thirdQuotientLeaf` for the two finite composites,
`FarTopology.Subfactor.isomorphic_of_suThreeFourLeaf`,
`FarTopology.Subfactor.isomorphic_of_tensorLeaf`,
`FarTopology.Subfactor.isomorphic_of_twoDTwoLeaf`,
`FarTopology.Subfactor.isomorphic_of_twoDTwoDualLeaf`,
`FarTopology.Subfactor.isomorphic_of_q3333Leaf`,
`FarTopology.Subfactor.isomorphic_of_cyclicSpokeLeaf`,
`FarTopology.Subfactor.isomorphic_of_cyclicSpokeDualLeaf` and
`FarTopology.Subfactor.isomorphic_of_q4442Leaf` for the others.
Models (`FarTopology.Subfactor.exists_fifteen_models`).
Departures: graphs with double edges, which a lemma there excludes by results of Ostrik, Sunder and
Vijayarajan, are among the states of the tables; four spokes, where it cites Schou, are settled by
`FarTopology.Subfactor.settles_noLeafSpokes` and `FarTopology.Subfactor.settles_oneLeafSpokes`. For
the other weeds Popa's stability theorem is `SmallIndexSubfactors.popa_stability` and the doubly
one-by-one entries of a connection are `SmallIndexSubfactors.wt_mul_wt_eq_of_oneByOne`; in place of
quadratic tangles, Penneys's triple point obstruction and the theorem of Calegari and Guo they are
killed by weight inequalities, products by even vertices, branch squares
(`FarTopology.Subf.sq_le_of_no_common`) and, for one translate of W10.3 and W10.4, a formal
codegree. The vines are killed by cyclotomicity of the index
(`SmallIndexSubfactors.sq_modulus_mem_maxCyclotomic`) with certificates for each translate
(`FarTopology.Subfactor.false_of_cyclotomicKill`). Uniqueness is proved by solving the biunitary
cells up to gauge, and the spoke models come from connections with flat fields checked in the
kernel. -/
theorem fifteen_standardInvariants_index_five_to_five_quarter_proved :
    ∃ (H : Fin 15 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ N k ≤ M k ∧
        5 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInfty ∧
        ¬ VonNeumannAlgebra.IsPrincipalGraph (N k) (M k) PointedGraph.dynkinAInftyInfty) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → P ≤ Q →
        5 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q ≤ ENNReal.ofReal (21 / 4) →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty →
        ¬ VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInftyInfty →
        ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k) := by
  refine fifteen_of_classes (fun _ _ _ _ _ L => IsFreeRealised.{u} L)
    ![flipQuotientLeaf, thirdQuotientLeaf] (fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => h.isomorphic h')
    (fun i => ?_) ?_ ?_ exists_fifteen_models
  · fin_cases i
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => HasLeaf.isomorphic h h'
        fun _ _ _ _ _ _ _ _ => isomorphic_of_flipQuotientLeaf _ _
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => HasLeaf.isomorphic h h'
        fun _ _ _ _ _ _ _ _ => isomorphic_of_thirdQuotientLeaf _ _
  · intro _ _ _ _ _ L hst h01 hx hsi h
    rcases composite_class flipQuotientLeaf thirdQuotientLeaf (by decide +kernel)
      compositeFinalThree_all_thirdQuotientLeaf hst h01 hx hsi h with h | h | h | h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr ⟨0, Or.inl h⟩)), Or.inr (Or.inr (Or.inr ⟨0, Or.inr h⟩)),
      Or.inr (Or.inr (Or.inr ⟨1, Or.inl h⟩)), Or.inr (Or.inr (Or.inr ⟨1, Or.inr h⟩))]
  · intro _ _ _ _ _ L hst hR h01 h5 h21 hT h1
    refine exists_shape_of_settles (fun r hr => ?_) settles_fiveQuarterResidual hst hR h01 h5
      h21 hT h1
    fin_cases hr
    exacts [⟨_, FarTopology.Subf.closesWith_fiveQuarterTableTwo⟩,
      ⟨_, FarTopology.Subf.closesWith_fiveQuarterTableThree⟩,
      ⟨_, FarTopology.Subf.closesWith_fiveQuarterTableFour⟩]

end Subfactor
