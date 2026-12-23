/-
Euler chains and the combinatorial Euler structures that they represent (Turaev).
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler chains and Euler structures

Two Euler chains `ξ` and `η` in a finite CW complex `X` have a quotient `ξ / η` in `H₁(X)`.  They
define the same combinatorial Euler structure when it is trivial.  Adding a cycle `z` to an Euler
chain gives an Euler chain again, and so `H₁(X)` acts on the Euler structures.  The action is free
and transitive as soon as there is an Euler structure: two Euler structures `e` and `e'` differ by
exactly one class of `H₁(X)`, their quotient `e / e'`.

## Main definitions

* `Published2.EulerStructure.chainSetoid X`: the equivalence relation between Euler chains that
  define the same Euler structure.
* `Published2.EulerStructure.ofChain ξ`: the Euler structure `[ξ]` represented by an Euler chain.
* `Published2.EulerStructure.addCycle ξ z`: the Euler chain `ξ + z`.
* `Published2.EulerStructure.quotient e e'`: the quotient of two Euler structures.
-/

universe u

open Topology Topology.CWComplex AlgebraicTopology

namespace Published2.EulerStructure

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

variable (X) in
/-- Two Euler chains `ξ` and `η` in a finite CW complex `X` **define the same Euler structure** when
their quotient `ξ / η` in `H₁(X)` is trivial.  This is an equivalence relation.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the group `H₁(X)` is written additively, so the trivial class is `0`. -/
def chainSetoid : Setoid (EulerChain X) where
  r ξ η := ξ.IsQuotient η 0
  iseqv := ⟨fun ξ => ξ.isQuotient_self, fun h => by simpa using h.symm,
    fun h h' => by simpa using h.trans h'⟩

/-- The **Euler structure represented by an Euler chain** `ξ`, denoted by `[ξ]`.

See more: turaev-surgery-formula-torsions-sw p.14 -/
def ofChain (ξ : EulerChain X) : EulerStructure X :=
  EulerStructure.mk ξ

/-- The **sum of an Euler chain `ξ` and a singular 1-cycle `z`**: the Euler chain `ξ + z`, which has
the boundary of `ξ`.  The class of `z` in `H₁(X)` sends the Euler structure `[ξ]` to `[ξ + z]`.

See more: turaev-surgery-formula-torsions-sw p.14 -/
noncomputable def addCycle (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1) :
    EulerChain X :=
  ξ.addCycle z

/-- The **quotient** `e / e'` of two combinatorial Euler structures of a finite CW complex `X`: the
unique class `h` in `H₁(X)` with `h e' = e`.  For the Euler structures of two Euler chains `ξ` and
`η` it is the quotient `ξ / η` of these chains.

See more: turaev-surgery-formula-torsions-sw p.4 ; turaev-surgery-formula-torsions-sw p.14
Convention: the group `H₁(X)` is written additively, so the quotient is a difference and the action is written `h +ᵥ e'`. -/
noncomputable def quotient (e e' : EulerStructure X) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of X) :=
  (EulerStructure.existsUnique_vadd_eq e' e).choose

end Published2.EulerStructure
