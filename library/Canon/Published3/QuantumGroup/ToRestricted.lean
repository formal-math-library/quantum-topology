/-
The map from the quantum group of generators and relations to the one with divided powers.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# From generators and relations to divided powers

At a value `ζ` of the parameter there are two quantum groups: `U_ζ`, with the generators `E_i`,
`F_i`, `K_μ` and the usual relations, and Lusztig's restricted quantum group, which has divided
powers. The first maps to the second. At a root of unity the map is neither injective nor
surjective, and its image is the small quantum group.

## Main definitions

* `Published3.toRestrictedUq R k ζ hζ`: the canonical homomorphism from `U_ζ` to the restricted
  quantum group at `ζ`.
-/

namespace Published3

open QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (k : Type*) [Field k] (ζ : kˣ)

/-- The canonical homomorphism from the quantum group `U_ζ` over a field, given at the parameter `ζ`
by the generators `E_i`, `F_i`, `K_μ` and the usual relations, to Lusztig's restricted quantum group
at `ζ`, the form with divided powers: the homomorphism of algebras that takes every generator to the
element with the same name, so `E_i` to `E_i^(1)` and `F_i` to `F_i^(1)`.

See more: andersen-jantzen-soergel p.19
See more: andersen-jantzen-soergel p.19
See more: ganev-jordan-safronov p.7
Convention: the parameter satisfies `ζ_i ≠ ζ_i⁻¹` for `ζ_i = ζ ^ d_i`, as the relations of `U_ζ` divide by `ζ_i - ζ_i⁻¹`; in the source it is a root of unity of odd order. -/
noncomputable def toRestrictedUq (hζ : ∀ i, ζ ^ C.d i ≠ (ζ ^ C.d i)⁻¹) :
    Uq k ζ R →ₐ[k] RestrictedUq R k ζ :=
  RestrictedUq.ofUq R k ζ fun i h => hζ i (Units.ext (sub_eq_zero.1 h))

end Published3
