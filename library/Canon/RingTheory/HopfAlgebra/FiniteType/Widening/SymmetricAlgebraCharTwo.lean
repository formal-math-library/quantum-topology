import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

open TensorProduct

namespace HopfAlgebraFiniteTypeWidening.SymmetricAlgebraCharTwo

/-- In `S(𝔽₂)` with `x = ι 1` primitive (`SymmetricAlgebra.instBialgebra`), the square
`x²` is primitive too: `δ(x²) = x² ⊗ 1 + 1 ⊗ x²`, because the cross term `2 (x ⊗ x)` vanishes.
The ground field `ZMod 2` is not of characteristic zero (`not_charZero_zmod_two`), so the
source does not speak of this instance.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.1.5, unnumbered
(pdf p. 467).
Catalogue: qt-con-symmetric-algebra. -/
theorem comul_ι_one_sq_zmod_two :
    Coalgebra.comul (R := ZMod 2)
        (SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1 * SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1) =
      (SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1 * SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1) ⊗ₜ 1 +
        1 ⊗ₜ (SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1 * SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1) := by
  set x := SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1 with hx
  rw [Bialgebra.comul_mul, hx, SymmetricAlgebra.comul_ι, ← hx]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h2 : x ⊗ₜ[ZMod 2] x + x ⊗ₜ[ZMod 2] x = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rw [add_assoc, ← add_assoc (x ⊗ₜ[ZMod 2] x), h2, zero_add]

/-- The source's standing assumption fails at that instance: `ZMod 2` is not of characteristic
zero.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.1.5, unnumbered
(pdf p. 467).
Catalogue: qt-con-symmetric-algebra. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := fun h ↦ by
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
  exact absurd (Nat.cast_injective (R := ZMod 2) h2) (by decide)

/-- Mathlib's `SymmetricAlgebra.comul_ι` restated over `ℚ`, of characteristic zero: the generator
`x = ι 1` of `S(ℚ)` is primitive,
`δ(x) = x ⊗ 1 + 1 ⊗ x`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.1.5, unnumbered
(pdf p. 467).
Catalogue: qt-con-symmetric-algebra. -/
theorem comul_ι_one_rat :
    CharZero ℚ ∧ Coalgebra.comul (R := ℚ) (SymmetricAlgebra.ι ℚ ℚ 1) =
      SymmetricAlgebra.ι ℚ ℚ 1 ⊗ₜ 1 + 1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1 :=
  ⟨inferInstance, SymmetricAlgebra.comul_ι ℚ ℚ 1⟩

end HopfAlgebraFiniteTypeWidening.SymmetricAlgebraCharTwo
