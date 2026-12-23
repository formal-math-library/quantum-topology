/-
Monomials in the ring of q-characters.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# Monomials in q-characters

A monomial in the variables `Y_{i,a}^{±1}` is given by its exponents, so a product of monomials is a
sum of exponent vectors.

## Main definitions

* `Published2.QCharacter.stringMonomial r i k a`: the monomial
  `Y_{i,a} Y_{i,a r ^ 2} ⋯ Y_{i,a r ^ (2 k - 2)}`.
* `Published2.QCharacter.aMonomial C q v`: the product of the powers `A_{i,a} ^ v (i, a)`.
-/

namespace Published2.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine

/-- The exponent vector of the monomial `Y_{i,a} Y_{i,a r ^ 2} ⋯ Y_{i,a r ^ (2 k - 2)}` of a string
of `k` points.  For `r = q_i` it is the highest monomial of the Kirillov–Reshetikhin module
`W^{(i)}_{k,a}`.

See more: hernandez-kirillov-reshetikhin-conjecture p.8
Convention: the points `a` and `r` may lie in any group or monoid; in the source it is `ℂ^×`. -/
noncomputable def stringMonomial {I G : Type*} [Monoid G] (r : G) (i : I) (k : ℕ) (a : G) :
    I × G →₀ ℤ :=
  ∑ s ∈ Finset.range k, Finsupp.single (i, a * r ^ (2 * s)) 1

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The exponent vector of the monomial `∏ A_{i,a} ^ v (i, a)`, as an additive map in the
exponents `v`.

See more: hernandez-kirillov-reshetikhin-conjecture p.8
Convention: the exponents `v` may have any sign; the source has products of the inverses `A_{i,a}⁻¹`. -/
noncomputable def aMonomial : (I × ℂˣ →₀ ℤ) →+ (I × ℂˣ →₀ ℤ) :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ (aExponent C q x.1 x.2)

end Published2.QCharacter
