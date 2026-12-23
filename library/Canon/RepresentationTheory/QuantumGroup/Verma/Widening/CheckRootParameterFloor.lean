import Canon.RepresentationTheory.QuantumGroup.Verma
import Mathlib.Data.Rat.Floor

namespace QuantumGroup

namespace VermaAgreement

variable {R : Type*} [CommRing R]

/-- For every unit `v`, every biadditive `B` and every `γ`, the root parameter is
`v^⌊(γ|γ)/2⌋`, the floor taken of the rational number `(γ|γ)/2`. Where `(γ|γ)` is even this is
the printed `v^{(γ|γ)/2}`; where it is odd the exponent rounds toward `−∞`.
Catalogue: qt-not-quantum-integer-and-quantum-factorial. -/
theorem rootParameter_eq_zpow_floor {Q : Type*} [AddCommGroup Q] (v : Rˣ) (B : Q →+ Q →+ ℤ)
    (γ : Q) : rootParameter v B γ = v ^ ⌊(B γ γ : ℚ) / 2⌋ := by
  rw [rootParameter]
  congr 1
  have h := Rat.floor_intCast_div_natCast (B γ γ) 2
  push_cast at h
  exact h.symm

/-- The default value at odd `(γ|γ)`: where `B γ γ = 2 d + 1`, the root parameter is `v^d`, and
its square is `v^{(γ|γ) - 1}`, not `v^{(γ|γ)}`: no square root of `v^{(γ|γ)}` is picked there.
Catalogue: qt-not-quantum-integer-and-quantum-factorial. -/
theorem rootParameter_eq_zpow_of_eq_two_mul_add_one {Q : Type*} [AddCommGroup Q] (v : Rˣ)
    (B : Q →+ Q →+ ℤ) (γ : Q) (d : ℤ) (h : B γ γ = 2 * d + 1) :
    rootParameter v B γ = v ^ d ∧ rootParameter v B γ ^ 2 = v ^ (B γ γ - 1) := by
  have hd : B γ γ / 2 = d := by omega
  have hp : rootParameter v B γ = v ^ d := by rw [rootParameter, hd]
  refine ⟨hp, ?_⟩
  rw [hp, ← zpow_natCast, ← zpow_mul, h]
  congr 1
  push_cast
  ring

/-- A concrete guard on the floor: for the form `(a, b) ↦ -ab` on `ℤ` and `γ = 1`, so that
`(γ|γ) = -1`, the root parameter at `v = 2` over `ℚ` is `2⁻¹ = 1/2` (the exponent
`⌊-1/2⌋ = -1`), not `1` (the exponent `0` that a quotient rounded toward zero would give).
Catalogue: qt-not-quantum-integer-and-quantum-factorial. -/
theorem rootParameter_neg_mul_one :
    ((rootParameter (Units.mk0 (2 : ℚ) two_ne_zero) (-AddMonoidHom.mul) (1 : ℤ) : ℚˣ) : ℚ) =
        1 / 2 ∧
      ((rootParameter (Units.mk0 (2 : ℚ) two_ne_zero) (-AddMonoidHom.mul) (1 : ℤ) : ℚˣ) : ℚ) ≠
        1 := by
  have he : ((-AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) 1 1) / 2 = -1 := by decide
  have hv : ((rootParameter (Units.mk0 (2 : ℚ) two_ne_zero) (-AddMonoidHom.mul) (1 : ℤ) : ℚˣ) : ℚ)
      = 1 / 2 := by
    rw [rootParameter, he, zpow_neg_one, Units.val_inv_eq_inv_val, Units.val_mk0, one_div]
  refine ⟨hv, ?_⟩
  rw [hv]
  norm_num

end VermaAgreement

end QuantumGroup
