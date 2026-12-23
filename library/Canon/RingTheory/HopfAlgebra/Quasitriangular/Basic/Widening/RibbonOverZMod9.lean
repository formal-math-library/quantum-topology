import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.ReduceModChar

open TensorProduct MonoidAlgebra HopfAlgebra

namespace QuasitriangularWidening.RibbonOverZMod9

/-- The generator `-1` of `ℤˣ` in `(ℤ/9)[ℤˣ]`. -/
noncomputable def gen : MonoidAlgebra (ZMod 9) ℤˣ := single (-1) 1

/-- The super R-matrix `5 (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` over `ℤ/9`, where `5 = 2⁻¹`. -/
noncomputable def superR : MonoidAlgebra (ZMod 9) ℤˣ ⊗[ZMod 9] MonoidAlgebra (ZMod 9) ℤˣ :=
  (5 : ZMod 9) • (1 ⊗ₜ 1 + 1 ⊗ₜ gen + gen ⊗ₜ 1 - gen ⊗ₜ gen)

theorem gen_mul_gen : gen * gen = 1 := by simp [gen, single_mul_single, one_def]

theorem superR_mul_self : superR * superR = 1 := by
  simp only [superR, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, gen_mul_gen, one_mul, mul_one,
    Algebra.TensorProduct.one_def]
  match_scalars <;> reduce_mod_char

theorem isQuasitriangular_superR : IsQuasitriangular superR where
  isUnit := ⟨⟨_, _, superR_mul_self, superR_mul_self⟩, rfl⟩
  comul_op h := by rw [Coalgebra.comm_comul, mul_comm]
  comul_left := by
    simp [superR, gen, one_def, add_mul, mul_add, sub_mul, mul_sub, single_mul_single]
    match_scalars <;> reduce_mod_char
  comul_right := by
    simp [superR, gen, add_tmul, sub_tmul, one_def, add_mul, mul_add, sub_mul, mul_sub,
      single_mul_single]
    match_scalars <;> reduce_mod_char

/-- `((ℤ/9)[ℤˣ], R_super, g)` is a ribbon Hopf algebra.
Catalogue: qt-def-ribbon-hopf-algebra. -/
theorem isRibbon_superR_gen : IsRibbon superR gen := by
  refine .of_antipode_eq isQuasitriangular_superR ⟨⟨gen, gen, gen_mul_gen, gen_mul_gen⟩, rfl⟩
    (fun _ => Commute.all _ _) ?_ (by simp [gen, antipode_single])
  have : TensorProduct.comm (ZMod 9) _ _ superR = superR := by
    simp [superR]; abel_nf
  rw [this, superR_mul_self, mul_one]
  simp [gen]

/-- `ℤ/9` is not a field: `3` has no inverse, since `3 · 3 = 0`. -/
theorem not_isField : ¬ IsField (ZMod 9) := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (show (3 : ZMod 9) ≠ 0 by decide)
  have h3 : (3 : ZMod 9) = 0 := by
    calc (3 : ZMod 9) = 3 * (3 * b) := by rw [hb, mul_one]
      _ = (3 * 3) * b := by ring
      _ = 0 := by rw [show (3 : ZMod 9) * 3 = 0 by decide, zero_mul]
  exact absurd h3 (by decide)

/-- Over the base ring `ℤ/9`, which is not a field, whereas the source assumes a field, the group
algebra of `ℤˣ` with the super R-matrix
`5 (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` (`5 = 2⁻¹`, `g = -1`), written out here, is ribbon with
ribbon element `v = g`.
Catalogue: qt-def-ribbon-hopf-algebra. -/
theorem isRibbon_over_zmod9_and_not_isField :
    IsRibbon ((5 : ZMod 9) •
      ((1 : MonoidAlgebra (ZMod 9) ℤˣ) ⊗ₜ[ZMod 9] (1 : MonoidAlgebra (ZMod 9) ℤˣ) +
        (1 : MonoidAlgebra (ZMod 9) ℤˣ) ⊗ₜ[ZMod 9] single (-1 : ℤˣ) (1 : ZMod 9) +
        single (-1 : ℤˣ) (1 : ZMod 9) ⊗ₜ[ZMod 9] (1 : MonoidAlgebra (ZMod 9) ℤˣ) -
        single (-1 : ℤˣ) (1 : ZMod 9) ⊗ₜ[ZMod 9] single (-1 : ℤˣ) (1 : ZMod 9)))
      (single (-1 : ℤˣ) (1 : ZMod 9)) ∧
    ¬ IsField (ZMod 9) :=
  ⟨isRibbon_superR_gen, not_isField⟩

end QuasitriangularWidening.RibbonOverZMod9
