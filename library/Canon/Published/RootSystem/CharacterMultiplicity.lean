/-
The multiplicity of an irreducible character in a virtual character.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.RootSystem.Alcove

/-!
# Multiplicities in a virtual character

Let `C` be a Cartan datum of finite type. A virtual character of its semisimple Lie algebra is an
element of the group ring `ℤ[I → ℤ]` of the weight lattice that is fixed by the Weyl group. It is a
combination, in exactly one way, of the characters `χ_κ` of the simple modules of dominant highest
weights `κ`. The coefficient of `χ_κ` is the multiplicity of this simple module. By Weyl's character
formula the product of the virtual character with the alternant `A_ρ` is the combination, with the
same coefficients, of the alternants `A_(κ + ρ)`. Of these alternants only `A_(κ + ρ)` contains the
monomial `e^(κ + ρ)`, with the coefficient one, so that the multiplicity is the coefficient of this
monomial in the product.

## Main definitions

* `Published.RootSystem.characterMultiplicity C E κ`: the multiplicity of `χ_κ` in `E`.
-/

namespace Published.RootSystem

open QuantumGroup

/-- The *multiplicity* in the virtual character `E` of the simple module of highest weight `κ`, for
a Cartan datum `C` of finite type: the coefficient of `e^(κ + ρ)` in the product of `E` and the Weyl
alternant `A_ρ = ∑ w, sgn(w) e^(w ρ)`. It is the coefficient of the Weyl character `χ_κ` in the
expansion of `E` in the Weyl characters of the dominant weights.

Original citation: Humphreys, Introduction to Lie Algebras and Representation Theory.
See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Theorem 26.4 and Corollary
26.5; Kirillov, Introduction to Lie Groups and Lie Algebras, Example 8.48)
Convention: the multiplicity is zero for a weight `κ` that is not dominant; the formula is kept for elements `E` that are not fixed by the Weyl group and for data that are not of finite type. -/
noncomputable def characterMultiplicity {I : Type*} [Fintype I] (C : CartanDatum I)
    (E : AddMonoidAlgebra ℤ (I → ℤ)) (κ : I → ℤ) : ℤ :=
  if C.IsDominant κ then (E * C.weylAlternant C.rho).coeff (κ + C.rho) else 0

end Published.RootSystem
