/-
The projection of the quantum group of sl₂ at a root of unity onto the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.QuantumGroup.SmallSlTwo

/-!
# The small quantum group as a quotient

At a root of unity `ζ` of odd order `ℓ` the small quantum group `u_ζ(sl₂)` is the quotient of the
quantum group `U_ζ(sl₂)` by the relations `E ^ ℓ = F ^ ℓ = 0` and `K ^ ℓ = 1`.

## Main definition

* `Published3.smallQuotient ζ ℓ`: the projection from `U_ζ(sl₂)` to `u_ζ(sl₂)`.
-/

open QuantumGroup

namespace Published3

universe u

variable {k : Type u} [Field k]

/-- The **projection** of the quantum group `U_ζ(sl₂)` onto the small quantum group `u_ζ(sl₂)`: the
homomorphism of algebras that sends the generators `E`, `F`, `K` to the generators with the same
names, and so `K⁻¹` to `K ^ (ℓ - 1)`.

See more: egno-tensor-categories p.119
Convention: defined for every unit `ζ` of the field and every `ℓ > 0`; the source has `ℓ ≥ 3` odd and `ζ` of order `ℓ`. -/
noncomputable def smallQuotient (ζ : kˣ) (ℓ : ℕ) [NeZero ℓ] :
    QuantumSlTwo ζ →ₐ[k] SmallSlTwo ζ ℓ :=
  have hK : SmallSlTwo.K ζ ℓ * SmallSlTwo.K ζ ℓ ^ (ℓ - 1) = 1 := by
    rw [mul_pow_sub_one (NeZero.ne ℓ), SmallSlTwo.K_pow]
  QuantumSlTwo.lift ζ (SmallSlTwo.E ζ ℓ) (SmallSlTwo.F ζ ℓ) (SmallSlTwo.K ζ ℓ)
    (SmallSlTwo.K ζ ℓ ^ (ℓ - 1)) hK
    (by rw [pow_sub_one_mul (NeZero.ne ℓ), SmallSlTwo.K_pow])
    (by rw [SmallSlTwo.K_mul_E, smul_mul_assoc, mul_assoc, hK, mul_one])
    (by rw [SmallSlTwo.K_mul_F, smul_mul_assoc, mul_assoc, hK, mul_one, zpow_neg, zpow_ofNat])
    (SmallSlTwo.E_mul_F_sub ζ ℓ)

end Published3
