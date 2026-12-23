/-
The isomorphism between cellular and singular homology, and homology orientations.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.AlgebraicTopology.HomologyOrientationB

/-!
# Cellular and singular homology classes that correspond to each other

The homology of the cellular chain complex `C_*(X; R)` of a CW complex `X` is naturally isomorphic
to the singular homology `H_*(X; R)`.  This file has the isomorphism in the form of its graph, the
relation between a cellular and a singular homology class that correspond to each other, and uses
it to say when a graded basis of the homology of `C_*(X; ℝ)` determines a homology orientation of
`X`.

## Main definitions

* `Published2.CellularHomology.Corresponds R n a ξ`: the classes `a` and `ξ` correspond.
* `Published2.CellularHomology.Determines h ω`: the graded basis `h` of the homology of
  `C_*(X; ℝ)` determines the homology orientation `ω`.
-/

namespace Published2.CellularHomology

open CategoryTheory AlgebraicTopology Topology

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

/-- The class `a` in the `n`-th homology of the cellular chain complex `C_*(X; R)` of a CW complex
`X` and the class `ξ` in the singular homology `H_n(X; R)` correspond to each other under the
natural isomorphism of cellular and singular homology.  That is, some singular homology class of
the `n`-skeleton `X^n` is carried to `ξ` by the inclusion of `X^n` in `X`, and to a cellular cycle
with homology class `a` by the map to the cellular chains `C_n(X; R) = H_n(X^n, X^(n-1); R)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.17.
See more: Friedl, Algebraic topology I-VI, Proposition 48.4
Convention: it is a standard fact that the two homologies are naturally isomorphic; the relation is the graph of the usual isomorphism. -/
def Corresponds (R : Type v) [CommRing R] (n : ℕ)
    (a : (RelCWComplex.cellularChainComplexB R (id : X → X) (Set.univ : Set X)).homology n)
    (ξ : (singularChainComplexB R X).homology n) : Prop :=
  RelCWComplex.IsCellularRepresentative R (id : X → X) n a ξ

/-- The graded basis `h` of the homology of the real cellular chain complex `C_*(X; ℝ)` of a CW
complex `X`, a basis `h n` for every degree `n`, determines the homology orientation `ω` of `X`:
the graded basis of the singular homology `H_*(X; ℝ)` that corresponds to `h` determines `ω`.

See more: turaev-surgery-formula-torsions-sw p.15 -/
def Determines {k : ℕ → ℕ}
    (h : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n))
    (ω : HomologyOrientation X) : Prop :=
  ∃ hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)),
    (∀ n j, Corresponds ℝ n (h n j) (hS n j)) ∧ ω.IsPositive hS

end Published2.CellularHomology
