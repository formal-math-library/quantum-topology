import Canon.Hopf.Integral
import Canon.Published2.SmallSlTwoPBW
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Integral
import Mathlib.Tactic.NormNum

/-!
# Tests for the PBW basis of the small quantum group of `sl₂`

* The elements of the basis are the ordered monomials; `F`, `K`, `E` and `1` are among them, and the
  algebra has dimension `ℓ ^ 3`.
* Multiplication by `F` on the left and by `E` on the right raises an exponent, and the top
  exponents are killed.  The product `E F` is no element of the basis but a combination of three of
  them.
* The coordinate along `F ^ (ℓ - 1) K E ^ (ℓ - 1)` is an integral on the Hopf algebra.
* The condition on `ζ` is needed: for `ζ = 2` and `ℓ = 3` the monomials are linearly dependent.
* The basis is the one that the library has for roots of unity of odd order.
-/

namespace Published2.SmallSlTwoPBW.Tests

open QuantumGroup QuantumGroup.SmallSlTwo

universe u

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ) (h : (ζ : k) ^ (2 * ℓ) = 1)

/-- The elements of the basis are the ordered monomials. -/
theorem basis_apply (a b c : Fin ℓ) :
    basis ζ ℓ h (a, b, c) = F ζ ℓ ^ (a : ℕ) * K ζ ℓ ^ (b : ℕ) * E ζ ℓ ^ (c : ℕ) :=
  Module.Basis.mk_apply _ _ _

include h in
/-- The small quantum group has dimension `ℓ ^ 3`. -/
theorem finrank_eq : Module.finrank k (SmallSlTwo ζ ℓ) = ℓ ^ 3 := by
  rw [Module.finrank_eq_card_basis (basis ζ ℓ h), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- The unit and the generators `F`, `K` and `E` are elements of the basis. -/
theorem basis_generators (hℓ : 1 < ℓ) :
    basis ζ ℓ h (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) = 1 ∧
    basis ζ ℓ h (⟨1, hℓ⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) = F ζ ℓ ∧
    basis ζ ℓ h (⟨0, by omega⟩, ⟨1, hℓ⟩, ⟨0, by omega⟩) = K ζ ℓ ∧
    basis ζ ℓ h (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, hℓ⟩) = E ζ ℓ := by
  simp [basis_apply]

/-- Multiplication by `F` on the left raises the first exponent. -/
theorem F_mul_basis (a : ℕ) (ha : a + 1 < ℓ) (b c : Fin ℓ) :
    F ζ ℓ * basis ζ ℓ h (⟨a, by omega⟩, b, c) = basis ζ ℓ h (⟨a + 1, ha⟩, b, c) := by
  simp only [basis_apply, pow_succ' _ a, mul_assoc]

/-- Multiplication by `E` on the right raises the last exponent. -/
theorem basis_mul_E (a b : Fin ℓ) (c : ℕ) (hc : c + 1 < ℓ) :
    basis ζ ℓ h (a, b, ⟨c, by omega⟩) * E ζ ℓ = basis ζ ℓ h (a, b, ⟨c + 1, hc⟩) := by
  simp only [basis_apply, pow_succ _ c, mul_assoc]

/-- The elements with the top exponents of `F` and `E` are killed by `F` from the left and by `E`
from the right. -/
theorem mul_basis_top (hℓ : 0 < ℓ) (b : Fin ℓ) :
    F ζ ℓ * basis ζ ℓ h (⟨ℓ - 1, by omega⟩, b, ⟨ℓ - 1, by omega⟩) = 0 ∧
    basis ζ ℓ h (⟨ℓ - 1, by omega⟩, b, ⟨ℓ - 1, by omega⟩) * E ζ ℓ = 0 := by
  have e : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
  rw [basis_apply]
  constructor
  · rw [← mul_assoc, ← mul_assoc, ← pow_succ', e, F_pow, zero_mul, zero_mul]
  · rw [mul_assoc, ← pow_succ, e, E_pow, mul_zero]

/-- The product `E F` in the basis: it has coordinates along `F E`, `K` and `K ^ (ℓ - 1)`. -/
theorem E_mul_F_eq (hℓ : 1 < ℓ) : E ζ ℓ * F ζ ℓ =
    basis ζ ℓ h (⟨1, hℓ⟩, ⟨0, by omega⟩, ⟨1, hℓ⟩) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (basis ζ ℓ h (⟨0, by omega⟩, ⟨1, hℓ⟩, ⟨0, by omega⟩) -
        basis ζ ℓ h (⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩, ⟨0, by omega⟩)) := by
  have e := sub_eq_iff_eq_add'.1 (E_mul_F_sub ζ ℓ)
  simpa [basis_apply] using e

/-- The condition on `ζ` cannot be dropped: for `ζ = 2` in the rational numbers and `ℓ = 3` the
generator `E` vanishes, so that the monomials are linearly dependent. -/
theorem not_linearIndependent (z : ℚˣ) (hz : (z : ℚ) = 2) :
    ¬ LinearIndependent ℚ fun i : Fin 3 × Fin 3 × Fin 3 ↦
      F z 3 ^ (i.1 : ℕ) * K z 3 ^ (i.2.1 : ℕ) * E z 3 ^ (i.2.2 : ℕ) := fun hi ↦ by
  have hE : E z 3 = 0 := by
    have e := K_pow_mul_E z 3 3
    rw [K_pow, one_mul, mul_one, hz] at e
    have e' : (((2 : ℚ) ^ 2) ^ 3 - 1) • E z 3 = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact (smul_eq_zero.1 e').resolve_left (by norm_num)
  refine hi.ne_zero (0, 0, 1) ?_
  simp [hE]

/-- A root of unity of order `ℓ` satisfies the condition. -/
theorem pow_two_mul [Fact (IsPrimitiveRoot (ζ : k) ℓ)] : (ζ : k) ^ (2 * ℓ) = 1 := by
  rw [mul_comm, pow_mul, (Fact.out : IsPrimitiveRoot (ζ : k) ℓ).pow_eq_one, one_pow]

section Odd

variable [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The basis is the one that the library has for roots of unity of odd order `ℓ`, where the
exponents of `K` are integers modulo `ℓ`. -/
theorem basis_eq_pbwBasis [NeZero ℓ] (a c : Fin ℓ) (b : ZMod ℓ) :
    basis ζ ℓ (pow_two_mul ζ ℓ) (a, ⟨b.val, b.val_lt⟩, c) = pbwBasis ζ ℓ (a, b, c) :=
  (basis_apply ζ ℓ _ _ _ _).trans (pbwBasis_apply ζ ℓ (a, b, c)).symm

/-- The coordinate along `F ^ (ℓ - 1) K E ^ (ℓ - 1)` is an integral on the Hopf algebra. -/
theorem isRightIntegralOn_coord (hℓ : 1 < ℓ) :
    Hopf.IsRightIntegralOn k ((basis ζ ℓ (pow_two_mul ζ ℓ)).coord
      (⟨ℓ - 1, by omega⟩, ⟨1, hℓ⟩, ⟨ℓ - 1, by omega⟩)) := by
  have : NeZero ℓ := ⟨by omega⟩
  have h1 : (1 : ZMod ℓ).val = 1 := by
    have : Fact (1 < ℓ) := ⟨hℓ⟩
    exact ZMod.val_one ℓ
  have e : (basis ζ ℓ (pow_two_mul ζ ℓ)).coord (⟨ℓ - 1, by omega⟩, ⟨1, hℓ⟩, ⟨ℓ - 1, by omega⟩) =
      pbwCoord ζ ℓ 1 := by
    refine (pbwBasis ζ ℓ).ext fun ⟨a, b, c⟩ ↦ ?_
    rw [← basis_eq_pbwBasis, Module.Basis.coord_apply, Module.Basis.repr_self, basis_eq_pbwBasis,
      pbwCoord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, Fin.ext_iff, ← (ZMod.val_injective ℓ).eq_iff (a := b), h1]
  rw [e]
  exact isRightIntegralOn_pbwCoord ζ ℓ

end Odd

end Published2.SmallSlTwoPBW.Tests
