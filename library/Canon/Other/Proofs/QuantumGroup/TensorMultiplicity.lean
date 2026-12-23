import Canon.Other.Proofs.QuantumGroup.WeylCharacter

/-!
# Multiplicities in tensor products of irreducible modules

For a Cartan datum of finite type, the product of two Weyl characters is a combination of Weyl
characters with unique coefficients. These are the multiplicities of the irreducible modules in the
tensor product of two irreducible modules of the semisimple Lie algebra.

## Main definitions

* `Canon.CartanDatum.weylCharacter`: the character of a dominant weight.
* `Canon.CartanDatum.tensorMultiplicity`: the multiplicity of `V(κ)` in `V(λ) ⊗ V(μ)`.
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The character of the irreducible module of highest weight `l`, given by Weyl's formula, and
zero when `l` has none. The formula has at most one solution (`IsWeylCharacter.unique`), so the
choice is harmless. -/
def weylCharacter (l : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) :=
  open scoped Classical in
  if h : ∃ χ, D.IsWeylCharacter l χ then h.choose else 0

/-- The multiplicity `m_{λμ}^κ` of the irreducible module `V(κ)` in `V(λ) ⊗ V(μ)`, as a function of
`κ`: the coefficients, supported on dominant weights, with
`χ(λ) χ(μ) = ∑ κ, m_{λμ}^κ • χ(κ)` for the characters given by Weyl's formula.


-/
def tensorMultiplicity (l m : I → ℤ) : (I → ℤ) →₀ ℤ :=
  open scoped Classical in
  if h : ∃ c : (I → ℤ) →₀ ℤ, D.IsFiniteType ∧
      (∀ κ ∈ c.support, D.weightLattice.IsDominant κ) ∧
      D.weylCharacter l * D.weylCharacter m = c.sum fun κ n => n • D.weylCharacter κ
  then h.choose else 0

end Canon.CartanDatum
