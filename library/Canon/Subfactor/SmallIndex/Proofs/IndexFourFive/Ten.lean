import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.ExtendedHaagerupExists
import Canon.Subfactor.SmallIndex.Proofs.GHJ3311NotSelfDual
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Runs.FourCloses
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Runs.ThreeCloses
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Runs.TwoCloses
import Canon.Subfactor.SmallIndex.Proofs.Izumi2221Model
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts
import Canon.Subfactor.SmallIndex.Statements

/-!
# Index between four and five

The classification of the standard invariants of extremal subfactors of index in `(4, 5)`.

## Main results

* `Subfactor.ten_standardInvariants_index_between_four_five_proved`
-/

open scoped ENNReal
open SmallIndexSubfactors

universe u

namespace Subfactor

/-- **Extremal subfactors of index strictly between four and five.** There are ten extremal
subfactors with index in `(4, 5)` whose standard invariants are not Temperley–Lieb–Jones and are
pairwise not isomorphic, and every extremal subfactor with index in `(4, 5)` has the standard
invariant of one of them or is Temperley–Lieb–Jones with principal graph `A∞`.

Route: the outline in Section 5 of Jones–Morrison–Snyder, on λ-lattices. An extremal inclusion
with index in `(4, 5)` is irreducible (`SmallIndexSubfactors.isIrreducible_of_lt_five`), and it is
Temperley–Lieb–Jones, with graph `A∞`
(`SmallIndexSubfactors.isPrincipalGraph_dynkinAInfty_of_isTemperleyLiebJones`), or has a graph
that branches; `SmallIndexSubfactors.ten_of_parts` puts the five models, their duals and the bound
of ten classes together.
Enumeration by the odometer with associativity and an exact test of the norm bound:
`SmallIndexSubfactors.soundFrom_searchFilters`, used by
`SmallIndexSubfactors.exists_isomorphic_of_search` on tables of states that the kernel checks.
Supertransitivity one: `SmallIndexSubfactors.isChain_three_of_sq_mem_Ioo`.
Triple point obstruction: `SmallIndexSubfactors.false_of_crossDead`.
The weeds: B by Popa's stability (`SmallIndexSubfactors.popa_stability`,
`SmallIndexSubfactors.false_of_stableBreakDead`, `SmallIndexSubfactors.false_of_weedBDead`), C and
F by the triple point inequality (`SmallIndexSubfactors.false_of_weedCDead`,
`SmallIndexSubfactors.false_of_weedFDead`), Q and Q′ at the quadruple point
(`SmallIndexSubfactors.false_of_spokeQDead`, `SmallIndexSubfactors.false_of_spokeOneDead`,
`SmallIndexSubfactors.false_of_branchedArmDead`).
The vines and finished states: cyclotomicity of the index with an effective bound on the
translate and one certificate for each translate left
(`SmallIndexSubfactors.exists_of_finishedLeaf`).
Uniqueness for each pair of graphs: `SmallIndexSubfactors.isomorphic_of_haagerupLeaf`,
`SmallIndexSubfactors.isomorphic_of_haagerupDualLeaf`, `SmallIndexSubfactors.isomorphic_of_ehLeaf`,
`SmallIndexSubfactors.isomorphic_of_ehDualLeaf`, `SmallIndexSubfactors.isomorphic_of_ahLeaf`,
`SmallIndexSubfactors.isomorphic_of_ahDualLeaf`,
`SmallIndexSubfactors.isomorphic_of_three_ghjLeaf` and
`SmallIndexSubfactors.isomorphic_of_three_q2221Leaf`.
Constructions: `SmallIndexSubfactors.exists_haagerup_extremal_not_selfDual`,
`SmallIndexSubfactors.exists_extendedHaagerup`,
`SmallIndexSubfactors.exists_asaedaHaagerup_extremal_not_selfDual`,
`SmallIndexSubfactors.exists_ghj3311_not_selfDual`,
`SmallIndexSubfactors.exists_izumi2221_chiral`.
Departures: the enumeration is repeated here with its own list of stopping states, among them a
second dual data of the weed B, a forked branch at a quadruple point and chains
that end (`SmallIndexSubfactors.fourFiveLeaf`,
`SmallIndexSubfactors.exists_shape_of_fourFiveLeaf`); no intermediate subfactor is used for
supertransitivity one, but Jones's index values and the symmetry of the principal graphs; weed B
is excluded by counting the self-dual vertices, not by the tails of `A∞`; the bound on the
translates of a vine is not the published one; uniqueness is proved by solving the biunitary
cells up to gauge, and the extended Haagerup subfactor is built from a connection with verified
cells, not in the graph planar algebra. -/
theorem ten_standardInvariants_index_between_four_five_proved :
    ∃ (H : Fin 10 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsExtremal (N k) (M k) ∧ 4 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) < 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), IsExtremal P Q → 4 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q < 5 →
        (IsTemperleyLiebJones P Q ∧
            VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty) ∨
          ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      (VonNeumannAlgebra.jonesIndex (N 0) (M 0) = ENNReal.ofReal ((5 + √13) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 0) (M 0) PointedGraph.haagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 0) (M 0) PointedGraph.haagerupDual ∧
        HaveDualStandardInvariants (N 0) (M 0) (N 1) (M 1)) ∧
      (VonNeumannAlgebra.jonesIndex (N 2) (M 2) = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 2) (M 2) PointedGraph.extendedHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 2) (M 2) PointedGraph.extendedHaagerupDual ∧
        HaveDualStandardInvariants (N 2) (M 2) (N 3) (M 3)) ∧
      (VonNeumannAlgebra.jonesIndex (N 4) (M 4) = ENNReal.ofReal ((5 + √17) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 4) (M 4) PointedGraph.asaedaHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 4) (M 4) PointedGraph.asaedaHaagerupDual ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 5) (M 5)) ∧
      (VonNeumannAlgebra.jonesIndex (N 6) (M 6) = ENNReal.ofReal (3 + √3) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 6) (M 6) PointedGraph.ghj3311 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 6) (M 6) PointedGraph.ghj3311 ∧
        HaveDualStandardInvariants (N 6) (M 6) (N 7) (M 7)) ∧
      VonNeumannAlgebra.jonesIndex (N 8) (M 8) = ENNReal.ofReal ((5 + √21) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 8) (M 8) PointedGraph.izumi2221 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 8) (M 8) PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants (N 8) (M 8) (N 8) (M 8) ∧
        ∃ θ : (M 8).toStarSubalgebra ≃+* (M 9).toStarSubalgebra,
          IsComplexConjugateVia (N 8) (M 8) (N 9) (M 9) θ :=
  ten_of_parts exists_haagerup_extremal_not_selfDual exists_extendedHaagerup
    exists_asaedaHaagerup_extremal_not_selfDual exists_ghj3311_not_selfDual exists_izumi2221_chiral
    (exists_isomorphic_of_search 3 (by norm_num) (fourFiveLeaf 3)
      (fun _ _ _ _ _ L hst hL h4 h5 _ _ _ _ _ _ _ hm hr hmr hc hc' hn h hleaf =>
        exists_shape_of_fourFiveLeaf L hst hL h4 h5 le_rfl hm hr hmr hc hc' hn h hleaf)
      fun r hr => by
        fin_cases hr
        exacts [⟨_, closesWith_fourFiveStatesTwo⟩, ⟨_, closesWith_fourFiveStatesThree⟩,
          ⟨_, closesWith_fourFiveStatesFour⟩])

end Subfactor
