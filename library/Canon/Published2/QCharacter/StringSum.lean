/-
The q-characters of Kirillov–Reshetikhin modules in the direction of one node.
-/
import Canon.Published2.QCharacter.Monomials

/-!
# The monomials below a string

A Kirillov–Reshetikhin module of quantum affine `𝔰𝔩₂` with `k` points has `k + 1` monomials, each
with multiplicity one.  They arise from the highest one by dividing by one monomial `A_b` after the
other.  For any other type the same products of the `A_{i,b}` at a node `i` give the part of the
q-character that the node `i` produces from the highest monomial.

## Main definition

* `Published2.QCharacter.stringSum C q i k a`: the sum of these `k + 1` monomials.
-/

namespace Published2.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The sum of the `k + 1` monomials
`m`, `m A_{i,b}⁻¹`, `m A_{i,b}⁻¹ A_{i,b q_i ^ (-2)}⁻¹`, … for the highest monomial
`m = Y_{i,a} Y_{i,a q_i ^ 2} ⋯ Y_{i,a q_i ^ (2 k - 2)}` of the Kirillov–Reshetikhin module
`W^{(i)}_{k,a}` and `b = a q_i ^ (2 k - 1)`; the last of them has all the factors down to
`A_{i,a q_i}⁻¹`.  For `𝔰𝔩₂` it is the q-character of this module.

See more: hernandez-leclerc-cluster-algebras-quantum p.17
See more: hernandez-kirillov-reshetikhin-conjecture p.9
Convention: for any Cartan datum and node; the sources have the formula for `𝔰𝔩₂`. -/
noncomputable def stringSum (i : I) (k : ℕ) (a : ℂˣ) : QCharacterRing I :=
  ∑ s ∈ Finset.range (k + 1), AddMonoidAlgebra.single
    (stringMonomial (qPow C q i) i k a -
      aMonomial C q (stringMonomial (qPow C q i) i s (a * qPow C q i ^ (2 * (k - s) + 1)))) 1

end Published2.QCharacter
