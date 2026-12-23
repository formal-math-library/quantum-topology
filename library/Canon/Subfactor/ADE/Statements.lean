import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.HyperfiniteSubfactor
import Canon.Subfactor.Conjugacy
import Canon.Subfactor.ComplexConjugation
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Norm
import Canon.VonNeumann.Hyperfinite

/-!
# Statements on subfactors of index at most 4

A subfactor is an inclusion `N ≤ M` of von Neumann algebras on one Hilbert space, both factors of
type II₁, and `VonNeumannAlgebra.IsPrincipalGraph N M Γ` says that the pointed graph `Γ` is its
principal graph.
-/

open scoped ENNReal

namespace Subfactor

open PointedGraph

universe u v w z

/-- **Principal graphs in index below 4.** Let `N ≤ M` be a subfactor of type II₁ of a hyperfinite
factor of type II₁ with `[M : N] < 4`. It has a principal graph, and every such graph is finite,
connected and without multiple edges, and its underlying graph is one of the Dynkin diagrams `Aₙ`
with `n ≥ 2`, `Dₙ` with `n ≥ 4`, `E₆`, `E₇` and `E₈`.

Catalogue: qt-thm-w-principal-graphs-of-subfactors-with-index-below
First proved or stated (we believe): Jones (1986), Braid groups, Hecke algebras and type II_1 factors. -/
theorem underlyingIsomorphic_ade_of_jonesIndex_lt_four {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hind : VonNeumannAlgebra.jonesIndex N M < 4) :
    (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ →
        (Finite V ∧ Γ.IsConnected ∧ ∀ a b, Γ.adj a b ≤ 1) ∧
          ((∃ n, 2 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeA n)) ∨
            (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeD n)) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 6) ∨ Γ.UnderlyingIsomorphic (dynkinTypeE 7) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 8)) := sorry

/-- **No `D` with an odd index and no `E₇`.** Let `R` be a hyperfinite factor of type II₁ and let
the factor `N ≤ R` have `[R : N] < 4`. Then `N` is a hyperfinite factor of type II₁ and
`N ≤ R` has a principal graph. Every such graph is finite and connected and has norm less than
`2`; its underlying graph is neither `Dₙ` with `n ≥ 5` odd nor `E₇`, and it is one of `Aₙ` with
`n ≥ 1`, `D₂ₙ` with `n ≥ 2`, `E₆` and `E₈`.

Catalogue: qt-thm-w-no-d-odd-or-e-7-principal-graphs-below-index-4
First proved or stated (we believe): Ocneanu (1988), Quantized groups, string algebras and Galois theory for algebras [announced]; Izumi (1991), Application of fusion rules to classification of subfactors; Kawahigashi (1995), On flatness of Ocneanu's connections on the Dynkin diagrams and classification of subfactors [independent, preprint 1990]. -/
theorem not_underlyingIsomorphic_dOdd_or_eSeven {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N R : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hyp : R.IsHyperfiniteB) (hN : N.IsFactorB) (hNR : N ≤ R)
    (hind : VonNeumannAlgebra.jonesIndex N R < 4) :
    (N.IsIIOneFactor ∧ N.IsHyperfiniteB) ∧
      (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N R Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N R Γ →
        (Finite V ∧ Γ.IsConnected ∧ Γ.graphNorm < 2) ∧
          (∀ n, 5 ≤ n → Odd n → ¬ Γ.UnderlyingIsomorphic (dynkinTypeD n)) ∧
          ¬ Γ.UnderlyingIsomorphic (dynkinTypeE 7) ∧
          ((∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeA n)) ∨
            (∃ n, 2 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeD (2 * n))) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 6) ∨ Γ.UnderlyingIsomorphic (dynkinTypeE 8)) :=
  sorry

/-- **Uniqueness for `Aₙ` and `D₂ₙ`.** Let `R` be a hyperfinite factor of type II₁ and `n ≥ 2`.
(a) Up to conjugacy by automorphisms of `R`, exactly one subfactor of `R` has as principal graph
`Aₙ` pointed at an end. (b) Likewise exactly one has `D₂ₙ`, pointed at the end of the path farther
from the branch vertex.

Catalogue: qt-thm-w-uniqueness-of-subfactors-with-principal-graph-a
First proved or stated (we believe): Ocneanu (1988), Quantized groups, string algebras and Galois theory for algebras [announced]; Popa (1990), Classification of subfactors: the reduction to commuting squares [analytic part]; Kawahigashi (1995), On flatness of Ocneanu's connections on the Dynkin diagrams and classification of subfactors [combinatorial part]. -/
theorem existsUnique_subfactor_dynkinTypeA_dynkinTypeD {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hyp : R.IsHyperfiniteB) (n : ℕ) (hn : 2 ≤ n) :
    ((∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeA n)) ∧
        ∀ N₁ N₂, VonNeumannAlgebra.IsPrincipalGraph N₁ R (dynkinTypeA n) →
          VonNeumannAlgebra.IsPrincipalGraph N₂ R (dynkinTypeA n) →
          AreConjugate N₁ R N₂ R) ∧
      ((∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeD (2 * n))) ∧
        ∀ N₁ N₂, VonNeumannAlgebra.IsPrincipalGraph N₁ R (dynkinTypeD (2 * n)) →
          VonNeumannAlgebra.IsPrincipalGraph N₂ R (dynkinTypeD (2 * n)) →
          AreConjugate N₁ R N₂ R) := sorry

/-- **Two complex conjugate subfactors for each of `E₆` and `E₈`.** A subfactor is here an
inclusion as in `IsFiniteIndexHyperfiniteSubfactor`. A complex conjugate of a
subfactor exists as a subfactor. For `n = 6, 8` some subfactor has principal graph with underlying
graph `Eₙ`; every such graph is `Eₙ` pointed at the end of a longest arm; every complex conjugate
subfactor of such a subfactor has the same principal graph and is not conjugate to it, and every
other such subfactor is conjugate to the one or to the other. So there are exactly two conjugacy
classes, and complex conjugation exchanges them.

Catalogue: qt-thm-w-two-complex-conjugate-hyperfinite-subfactors-for
First proved or stated (we believe): Ocneanu (1988), Quantized groups, string algebras and Galois theory for algebras [announced]; Bion-Nadal (1991), An example of a subfactor of the hyperfinite II_1 factor whose principal graph invariant is the Coxeter graph E_6 [existence for E_6]; Izumi (1994), On flatness of the Coxeter graph E_8 [existence for E_8]. -/
theorem two_complexConjugate_subfactors_dynkinTypeE :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), IsFiniteIndexHyperfiniteSubfactor N M →
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K)
          (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
          IsComplexConjugateVia N M P Q θ ∧ IsFiniteIndexHyperfiniteSubfactor P Q) ∧
      ∀ n, n = 6 ∨ n = 8 →
        (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
          IsFiniteIndexHyperfiniteSubfactor N M ∧ VonNeumannAlgebra.IsPrincipalGraph N M Γ ∧
            Γ.UnderlyingIsomorphic (dynkinTypeE n)) ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (N M : VonNeumannAlgebra H) (V : Type v) (Γ : PointedGraph V),
          IsFiniteIndexHyperfiniteSubfactor N M →
          VonNeumannAlgebra.IsPrincipalGraph N M Γ → Γ.UnderlyingIsomorphic (dynkinTypeE n) →
          Γ.Isomorphic (dynkinTypeE n) ∧
            ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
              (P Q : VonNeumannAlgebra K) (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
              IsComplexConjugateVia N M P Q θ →
              VonNeumannAlgebra.IsPrincipalGraph P Q Γ ∧ ¬ AreConjugate N M P Q ∧
                ∀ (L : Type z) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
                  (R S : VonNeumannAlgebra L) (W : Type v) (Δ : PointedGraph W),
                  IsFiniteIndexHyperfiniteSubfactor R S →
                  VonNeumannAlgebra.IsPrincipalGraph R S Δ →
                  Δ.UnderlyingIsomorphic (dynkinTypeE n) →
                  AreConjugate R S N M ∨ AreConjugate R S P Q :=
  sorry

/-- **Popa's principal graphs in index 4.** Let `N ≤ M` be factors of type II₁ with `M`
hyperfinite and `[M : N] = 4`. Then there is a principal graph, and the underlying graph of each
is (a) an extended Dynkin diagram: of type `A` on `n + 1` vertices with `n ≥ 1`, of type `D` on
`n + 1` vertices with `n ≥ 4`, or of type `E₆`, `E₇`, `E₈`; or (b) an infinite Dynkin diagram:
the one-sided path, the two-sided path, or the infinite diagram of type `D`.

Catalogue: qt-thm-w-popa-s-principal-graphs-at-jones-index-4
First proved or stated (we believe): Goodman, de la Harpe, Jones (1989), Coxeter graphs and towers of algebras [parts of the proof]; Popa (1990), Sur la classification des sous-facteurs d'indice fini du facteur hyperfini [announced]; Popa (1994), Classification of amenable subfactors of type II [outline of the classification]. -/
theorem underlyingIsomorphic_affine_or_infinite_of_jonesIndex_eq_four {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hind : VonNeumannAlgebra.jonesIndex N M = 4) :
    (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ →
        ((∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinA n)) ∨
            (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinD n)) ∨
            Γ.UnderlyingIsomorphic affineDynkinE6 ∨ Γ.UnderlyingIsomorphic affineDynkinE7 ∨
            Γ.UnderlyingIsomorphic affineDynkinE8) ∨
          (Γ.UnderlyingIsomorphic dynkinAInfty ∨ Γ.UnderlyingIsomorphic dynkinAInftyInfty ∨
            Γ.UnderlyingIsomorphic dynkinDInfty) := sorry

end Subfactor
