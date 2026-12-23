import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The basis of the twist matrices

A half twist of two strands acts on the two states by a triangular matrix in `A`. The inverse
squares of these matrices are, up to the scalar `A²`, the twist matrices at `p = A⁻⁴` in one
basis, with columns made of `e = (1 - p) A⁻²`.

## Main definitions

* `Canon.FourPuncturedSphere.stepMatrix`: the matrices of the half twists.

## Main results

* `Canon.FourPuncturedSphere.exists_inv_stepMatrix_sq_eq`: the change of basis.
-/

noncomputable section

open Matrix

namespace Canon.FourPuncturedSphere

open TwistMonodromy

variable {R : Type*} [CommRing R]

/-- The matrix of a half twist on the two states, `false` standing for the first centre. -/
def stepMatrix (A : Rˣ) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  cond b !![(↑A⁻¹ : R), (A : R); 0, -(A : R) ^ 3] !![-(A : R) ^ 3, 0; (A : R), (↑A⁻¹ : R)]

/-- The inverse of the half twist has the inverse parameter. -/
theorem stepMatrix_mul_inv (A : Rˣ) (b : Bool) : stepMatrix A b * stepMatrix A⁻¹ b = 1 := by
  have h : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [stepMatrix]
  all_goals first
    | linear_combination (((A : R) * ↑A⁻¹) ^ 2 + (A : R) * ↑A⁻¹ + 1) * h
    | linear_combination -(↑A⁻¹ : R) ^ 2 * h

/-- The half twists are invertible. -/
theorem inv_stepMatrix (A : Rˣ) (b : Bool) : (stepMatrix A b)⁻¹ = stepMatrix A⁻¹ b :=
  Matrix.inv_eq_right_inv (stepMatrix_mul_inv A b)

/-- **The inverse squares of the half twists are the twist matrices in one basis**, up to `A²`. -/
theorem exists_inv_stepMatrix_sq_eq {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot (A ^ 4) r)
    (hr : 4 ≤ r) : ∃ D : GL (Fin 2) ℂ, ∀ b, (stepMatrix A b)⁻¹ ^ 2 =
      (A : ℂ) ^ 2 • ((D : Matrix (Fin 2) (Fin 2) ℂ) *
        (monodromy (A⁻¹ ^ 4) (.of b) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((D⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  set p : ℂ := (↑A⁻¹ : ℂ) ^ 4 with hp
  have hpn : ∀ n, 0 < n → n < r → p ^ n ≠ 1 := fun n h0 hn h =>
    hA.inv.pow_ne_one_of_pos_of_lt h0.ne' hn (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← inv_pow, Units.val_pow_eq_pow_val, ← hp, h]))
  set e : ℂ := (1 - p) * (↑A⁻¹ : ℂ) ^ 2 with he
  have h1 : (1 : ℂ) - p ≠ 0 := sub_ne_zero.2 fun h =>
    hpn 1 one_pos (by omega) (by rw [pow_one, ← h])
  have hq : p ^ 2 + p + 1 ≠ 0 := fun h =>
    hpn 3 three_pos (by omega) (by linear_combination (p - 1) * h)
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(p ^ 2 - 1) * e, e; e ^ 2, p ^ 2 - 1]
  have hdet : D.det ≠ 0 := by
    rw [show D.det = e * ((1 - p) ^ 2 * (p ^ 2 + p + 1)) by
      simp [D, det_fin_two, he, hp]; ring]
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ A⁻¹.ne_zero))
      (mul_ne_zero (pow_ne_zero _ h1) hq)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero D hdet, fun b => ?_⟩
  set G := GeneralLinearGroup.mkOfDetNeZero D hdet
  suffices key : (stepMatrix A⁻¹ b) ^ 2 * D =
      (A : ℂ) ^ 2 • (D * (monodromy (A⁻¹ ^ 4) (.of b) : Matrix (Fin 2) (Fin 2) ℂ)) by
    calc (stepMatrix A b)⁻¹ ^ 2 = stepMatrix A⁻¹ b ^ 2 * ((G : Matrix (Fin 2) (Fin 2) ℂ) *
          ((G⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [G.mul_inv, mul_one, inv_stepMatrix]
      _ = _ := by
          rw [← mul_assoc, show (G : Matrix (Fin 2) (Fin 2) ℂ) = D from rfl, key, smul_mul_assoc]
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [stepMatrix, D, horizontal, vertical, sq, he, hp] <;>
    field_simp <;> ring

end Canon.FourPuncturedSphere

end
