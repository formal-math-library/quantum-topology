/-
The twist exponents of the weights in the root lattice.
-/
import Canon.RootSystem.Highest

/-!
# Twist exponents

When the framing of a component of a link grows by one, its quantum invariant is multiplied by
`q ^ ((λ, λ + 2ρ) / 2)`, where `λ` is the highest weight of the irreducible module that colours the
component.  The exponent is an integer if `λ` lies in the root lattice.

## Main definition

* `Published3.twistExponent`: the integer `(λ, λ + 2ρ) / 2`.
-/

namespace Published3

open QuantumGroup

/-- The **twist exponent** `(β, β + 2ρ) / 2` of an element `β` of the root lattice of a Cartan
datum: half the value of the quadratic Casimir element on the irreducible representation of highest
weight `β`.  It is an integer, since `(β, β)` and `2 (β, ρ)` are even.

See more: habiro-le-unified-simple-lie p.95
Original citation: Humphreys, Introduction to Lie algebras and representation theory.
See more: standard notion (half the value `(β, β + 2ρ)` of the quadratic Casimir element; Etingof, Lie groups
and Lie algebras, arXiv:2201.09397, §26.4, Lemma 26.6; Kleshchev, Lectures on Infinite Dimensional
Lie Algebras)
Convention: only the exponent of the factor `q ^ ((λ, λ + 2ρ) / 2)`, and only for `λ = β` in the root lattice; the form is `(α_i, α_j) = d i * a i j`. -/
def twistExponent {I : Type*} [Fintype I] (C : CartanDatum I) (β : I → ℤ) : ℤ :=
  C.form β (C.toWeight β + 2 • C.rho) / 2

end Published3
