/-
Twisted Alexander modules and polynomials of groups.
-/
import Canon.TwistedAlexander.Basic

/-!
# Twisted Alexander polynomials of groups

The twisted Alexander modules and polynomials of a group are those of its Eilenberg-MacLane space.

## Main definitions

* `Published3.groupAlexanderModule φ α i`: the `i`-th twisted Alexander module of a group.
* `Published3.IsGroupTwistedAlexanderPolynomial φ α i Δ`: `Δ` is an `i`-th twisted Alexander
  polynomial of a group.
-/

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace Published3

variable {G R V : Type} [Group G] [CommRing R] [AddCommGroup V] [Module R V]

/-- Let `G` be a group, `φ : G → ℤ` a homomorphism and `α` a representation of `G` on a module `V`
over a commutative ring `R`.  The *`i`-th twisted Alexander module* of `G` is the homology
`H_i(G; V[t^{±1}])` of the group with coefficients in `V[t^{±1}] = R[t^{±1}] ⊗_R V`, on which an
element `g` acts by `p ⊗ v ↦ t^{φ(g)} p ⊗ α(g) v`.  It is a module over `R[t^{±1}]`, and it is the
twisted homology of the Eilenberg-MacLane space `K(G, 1)`.

See more: friedl-vidussi-survey-twisted-alexander p.29
See more: friedl-vidussi-twisted-alexander-fibered p.7
See more: friedl-vidussi-twisted-alexander-fibered p.11
Convention: φ has values in ℤ, as in the second source; the survey allows torsion-free abelian groups. G, φ, R and V are arbitrary; the sources have G finitely generated or presented, φ non-trivial and V free of finite rank over a Noetherian factorial ring. -/
def groupAlexanderModule (φ : G →* Multiplicative ℤ) (α : Representation R G V) (i : ℕ) :
    ModuleCat R[T;T⁻¹] :=
  groupHomology (Rep.of (TwistedAlexanderB.coefficientRep φ α)) i

/-- The Laurent polynomial `Δ` is an *`i`-th twisted Alexander polynomial of the group* `G` with
respect to the homomorphism `φ : G → ℤ` and the representation `α`: it is an order of the
`R[t^{±1}]`-module `H_i(G; V[t^{±1}])`, the `i`-th twisted Alexander module of `G`.

See more: friedl-vidussi-survey-twisted-alexander p.29
See more: friedl-vidussi-twisted-alexander-fibered p.11
Convention: φ has values in ℤ, as in the second source; the survey allows torsion-free abelian groups. G, φ, R and V are arbitrary; the sources have G finitely presented, φ non-trivial and V free of finite rank over a Noetherian factorial ring. A module without a finite presentation has the order 0. -/
def IsGroupTwistedAlexanderPolynomial (φ : G →* Multiplicative ℤ) (α : Representation R G V)
    (i : ℕ) (Δ : R[T;T⁻¹]) : Prop :=
  Module.IsOrderB R[T;T⁻¹] (groupAlexanderModule φ α i) Δ

end Published3

end
