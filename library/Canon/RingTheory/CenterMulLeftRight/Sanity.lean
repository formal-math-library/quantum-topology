import Canon.RingTheory.CenterMulLeftRight
import Canon.Skein.Azumaya
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Ring.CenterMulLeftRightSanity

open scoped TensorProduct

open MulOpposite

section Commutative

variable (R : Type*) [CommRing R]

/-- In a commutative ring every elementary tensor over the centre is `(α β) ⊗ 1`, the
second factor being central. -/
theorem tmul_eq_mul_tmul_one (a : R) (b : Rᵐᵒᵖ) :
    a ⊗ₜ[Subring.center R] b = (a * b.unop) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) := by
  have hb : b = (⟨b.unop, Subring.mem_center_iff.2 fun g => mul_comm g b.unop⟩ :
      Subring.center R) • (1 : Rᵐᵒᵖ) := by
    apply unop_injective
    change b.unop = b.unop * 1
    rw [mul_one]
  conv_lhs => rw [hb]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  exact mul_comm _ _

/-- For a commutative ring the map is onto the endomorphisms that are linear over the centre,
which is the whole ring: such an endomorphism `f` is multiplication by `f 1`. (Over the integers
in place of the centre this fails: complex conjugation is additive and is not a multiplication.) -/
theorem centerMulLeftRight_surjective_of_commRing
    (f : Module.End (Subring.center R) R) :
    ∃ t : R ⊗[Subring.center R] Rᵐᵒᵖ, Ring.centerMulLeftRight R t = f := by
  refine ⟨(1 : R) ⊗ₜ op (f 1), LinearMap.ext fun x => ?_⟩
  rw [Ring.centerMulLeftRight_tmul_apply, unop_op, one_mul]
  have h := f.map_smul (⟨x, Subring.mem_center_iff.2 fun g => mul_comm g x⟩ : Subring.center R) 1
  have e : (⟨x, Subring.mem_center_iff.2 fun g => mul_comm g x⟩ : Subring.center R) • (1 : R) = x :=
    mul_one x
  rw [e] at h
  rw [h]
  rfl

/-- For a commutative ring the map is injective: a tensor is `(Ψ t)(1) ⊗ 1`. (Over the integers
in place of the centre this fails: `i ⊗ 1 - 1 ⊗ i` acts as zero on the complex numbers.) -/
theorem centerMulLeftRight_injective_of_commRing (t : R ⊗[Subring.center R] Rᵐᵒᵖ)
    (h : Ring.centerMulLeftRight R t = 0) : t = 0 := by
  have key : ∀ t : R ⊗[Subring.center R] Rᵐᵒᵖ,
      t = (Ring.centerMulLeftRight R t 1) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
    | tmul a b =>
      rw [Ring.centerMulLeftRight_tmul_apply, mul_one]
      exact tmul_eq_mul_tmul_one R a b
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ← hx, ← hy]
  rw [key t, h, LinearMap.zero_apply, TensorProduct.zero_tmul]

end Commutative

section General

variable (R : Type*) [Ring R]

/-- Value on an elementary tensor: `Ψ (α ⊗ β)` is `γ ↦ α * γ * β`. -/
theorem centerMulLeftRight_tmul (a : R) (b : Rᵐᵒᵖ) (x : R) :
    Ring.centerMulLeftRight R (a ⊗ₜ[Subring.center R] b) x = a * x * b.unop :=
  AlgHom.mulLeftRight_apply _ _ a b x

/-- The product of two elementary tensors acts by the composite: first the second factor, then
the first. -/
theorem centerMulLeftRight_tmul_mul_tmul (a a' : R) (b b' : Rᵐᵒᵖ) (x : R) :
    Ring.centerMulLeftRight R ((a ⊗ₜ[Subring.center R] b) * (a' ⊗ₜ[Subring.center R] b')) x =
      a * (a' * x * b'.unop) * b.unop := by
  rw [map_mul, Module.End.mul_apply, centerMulLeftRight_tmul, centerMulLeftRight_tmul]

/-- The unit `1 ⊗ 1` acts as the identity. -/
theorem centerMulLeftRight_one (x : R) :
    Ring.centerMulLeftRight R (1 : R ⊗[Subring.center R] Rᵐᵒᵖ) x = x := by
  rw [map_one, Module.End.one_apply]

/-- A central element may be moved across the tensor sign, and on either side it acts by
multiplication. -/
theorem centerMulLeftRight_center (z : Subring.center R) (x : R) :
    Ring.centerMulLeftRight R ((z : R) ⊗ₜ[Subring.center R] 1) x = z * x ∧
      Ring.centerMulLeftRight R (1 ⊗ₜ[Subring.center R] op (z : R)) x = z * x := by
  rw [centerMulLeftRight_tmul, centerMulLeftRight_tmul, unop_one, mul_one, unop_op, one_mul]
  exact ⟨rfl, (Subring.mem_center_iff.1 z.2) x⟩

/-- The map is the one that Mathlib gives for an algebra over a commutative ring, taken for `R`
over its centre. -/
theorem centerMulLeftRight_eq_mulLeftRight :
    Ring.centerMulLeftRight R = AlgHom.mulLeftRight (Subring.center R) R :=
  rfl

/-- The map is the map `Ψ` of the skein library. -/
theorem centerMulLeftRight_eq_azumayaMap :
    Ring.centerMulLeftRight R = Canon.Skein.azumayaMap R :=
  rfl

end General

/-- Value on `2 × 2` rational matrices: `E₁₂ ⊗ E₂₁` sends `E₂₂` to `E₁₂ E₂₂ E₂₁ = E₁₁`. -/
theorem centerMulLeftRight_matrix_apply :
    Ring.centerMulLeftRight (Matrix (Fin 2) (Fin 2) ℚ)
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[Subring.center (Matrix (Fin 2) (Fin 2) ℚ)]
        op !![0, 0; 1, 0]) !![0, 0; 0, 1] = !![1, 0; 0, 0] := by
  rw [centerMulLeftRight_tmul, unop_op]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The order of the factors matters: with the two matrices exchanged the product
`E₂₁ E₂₂ E₁₂` is zero. -/
theorem centerMulLeftRight_matrix_apply_swap :
    Ring.centerMulLeftRight (Matrix (Fin 2) (Fin 2) ℚ)
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[Subring.center (Matrix (Fin 2) (Fin 2) ℚ)]
        op !![0, 1; 0, 0]) !![0, 0; 0, 1] = 0 := by
  rw [centerMulLeftRight_tmul, unop_op]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Ring.CenterMulLeftRightSanity
