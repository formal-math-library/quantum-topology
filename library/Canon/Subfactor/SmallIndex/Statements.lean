import Canon.Subfactor.StandardInvariantClass
import Canon.Subfactor.GroupSubgroup
import Canon.Subfactor.Extremal
import Canon.Subfactor.ComplexConjugation
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.DualPrincipalGraph
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.IndexBelowFive
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Statements of the classification of subfactor standard invariants of small index

Standard invariants are counted up to isomorphism; `Fin n` numbers representing subfactors.
-/

open scoped ENNReal

namespace Subfactor

universe u

/-- **Extremal subfactors of index strictly between 4 and 5.** There are ten extremal subfactors
with index in `(4, 5)` whose standard invariants are not Temperley–Lieb–Jones and are pairwise not
isomorphic, such that the standard invariant of every extremal subfactor with index in `(4, 5)`
is either Temperley–Lieb–Jones, with principal graph `A∞`, or isomorphic to that of one of the
ten. Among the ten, number `0` has index `(5 + √13) / 2` and the Haagerup pair of graphs, number
`2` has index `8/3 + (2/3) Re ∛((13/2)(-5 - 3i√3))` and the extended Haagerup pair, number `4`
has index `(5 + √17) / 2` and the Asaeda–Haagerup pair, number `6` has index `3 + √3` and the
graph 3311 as both graphs; numbers `1`, `3`, `5`, `7` have the duals of their standard
invariants. Number `8` has index `(5 + √21) / 2`, the graph 2221 as both graphs and a self-dual
standard invariant, and number `9` is a complex conjugate of it.

Catalogue: qt-thm-w-extremal-subfactor-standard-invariants-with-inde
First proved or stated (we believe): Morrison, Snyder, Penneys, Peters, Tener, Izumi, Jones (2010–2012), Subfactors of index less than 5, parts 1–4 [four-part classification, authorship varies by part]; Haagerup (1994), Principal graphs of subfactors in the index range 4 < [M:N] < 3+√2 [earlier work on which the series builds]. -/
theorem ten_standardInvariants_index_between_four_five :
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
  sorry

/-- **Irreducible subfactors of index exactly 5.** Up to isomorphism exactly seven standard
invariants of irreducible subfactors of index `5` are not Temperley–Lieb–Jones, and each of the
seven is the standard invariant of a group–subgroup subfactor with `[G : H] = 5` or the dual of
one.

Catalogue: qt-thm-w-subfactor-standard-invariants-of-index-exactly-5
First proved or stated (we believe): Izumi, Morrison, Penneys, Peters, Snyder (2015), Subfactors of index exactly 5. -/
theorem seven_standardInvariants_index_five :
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
  sorry

/-- **Subfactor standard invariants of index in `(5, 21/4]`.** Up to isomorphism exactly fifteen
standard invariants of subfactors with index in `(5, 21/4]` have a principal graph that is
neither `A∞` nor the two-sided infinite path `A∞^(1)`.

Catalogue: qt-thm-w-classification-of-subfactor-standard-invariants
First proved or stated (we believe): Afzaly, Morrison, Penneys (2015), The classification of subfactors with index at most 5¼ [full classification]; Liu (2015), Composed inclusions of A_3 and A_4 subfactors [composite case]. -/
theorem fifteen_standardInvariants_index_five_to_five_quarter :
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
        ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k) :=
  sorry

end Subfactor
