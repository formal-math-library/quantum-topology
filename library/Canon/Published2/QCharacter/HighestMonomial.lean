import Canon.Published2.MonomialOrder

/-!
# The highest monomial of a q-character

## Main definition

* `Published2.QCharacter.IsHighestMonomial C q χ m`: the monomial `m` has the coefficient `1` in `χ`
  and all monomials of `χ` are below it.
-/

namespace Published2.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine

/-- The monomial `m` is the **highest monomial** of the Laurent polynomial `χ` in the variables
`Y_{i,a}`: it has the coefficient `1`, and it is the largest monomial of `χ` in the order of Frenkel
and Reshetikhin. That is, `χ = m (1 + ∑ c_p M_p)`, where every `M_p` is a product of one or more
monomials `A_{i,a}⁻¹`. The q-character of a simple module has a highest monomial.

See more: hernandez-leclerc-cluster-algebras-quantum p.16
See more: frenkel-mukhin-combinatorics-q-characters p.3 -/
def IsHighestMonomial {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (χ : QCharacterRing I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  χ.coeff m = 1 ∧ ∀ n, χ.coeff n ≠ 0 → MonomialOrder.IsBelow C q n m

end Published2.QCharacter
