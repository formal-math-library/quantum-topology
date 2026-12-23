import Canon.QuantumGroup.CompactMatrix
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Two finite groups as compact matrix quantum groups

The trivial group, with algebra `ℂ`, and the group with two elements, with algebra `ℂ × ℂ` and
fundamental matrix its nontrivial character.
-/

noncomputable section

namespace CompactMatrixQuantumGroup.Witnesses

open CStarMinTensor

/-- The trivial group. -/
def trivialGroup : CompactMatrixQuantumGroup.{0} 1 where
  carrier := ℂ
  fund := 1
  fund_mem_unitary := one_mem _
  isUnit_transpose := by rw [Matrix.transpose_one]; exact isUnit_one
  dense_adjoin := Dense.mono (fun z _ => StarSubalgebra.algebraMap_mem _ z) dense_univ
  comul := StarAlgHom.ofId ℂ (CStarMinTensor ℂ ℂ)
  comul_fund i j := by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq, map_one, Fintype.sum_subsingleton _ j,
      Matrix.one_apply_eq, tmul_one_one]

/-- The nontrivial character of the group with two elements. -/
def sign : ℂ × ℂ := (1, -1)

/-- The projection of the pairs with equal signs. -/
def evenProj : CStarMinTensor (ℂ × ℂ) (ℂ × ℂ) := (2⁻¹ : ℂ) • (1 + tmul sign sign)

theorem sign_mul_self : sign * sign = 1 := by ext <;> simp [sign]

theorem star_sign : star sign = sign := by ext <;> simp [sign]

theorem evenProj_mul_self : evenProj * evenProj = evenProj := by
  have h : tmul sign sign * tmul sign sign = 1 := by
    rw [tmul_mul_tmul, sign_mul_self, tmul_one_one]
  rw [evenProj, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, h]
  module

theorem star_evenProj : star evenProj = evenProj := by
  simp [evenProj, star_smul, CStarMinTensor.star_tmul, star_sign]

/-- The comultiplication `f ↦ ((g, h) ↦ f (g h))`. -/
def signComul : ℂ × ℂ →⋆ₐ[ℂ] CStarMinTensor (ℂ × ℂ) (ℂ × ℂ) where
  toFun z := z.1 • evenProj + z.2 • (1 - evenProj)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_mul' x y := by
    have h0 : evenProj * (1 - evenProj) = 0 := by rw [mul_sub, mul_one, evenProj_mul_self, sub_self]
    have h1 : (1 - evenProj) * evenProj = 0 := by rw [sub_mul, one_mul, evenProj_mul_self, sub_self]
    have h2 : (1 - evenProj) * (1 - evenProj) = 1 - evenProj := by
      rw [sub_mul, one_mul, h0, sub_zero]
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm, evenProj_mul_self,
      h0, h1, h2, smul_zero, add_zero, zero_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, smul_eq_mul, mul_one]
    rw [← smul_add, add_sub_cancel]
  map_star' x := by
    simp only [Prod.fst_star, Prod.snd_star, star_add, star_smul, star_sub, star_one, star_evenProj]

theorem signComul_sign : signComul sign = tmul sign sign := by
  change sign.1 • evenProj + sign.2 • (1 - evenProj) = tmul sign sign
  simp only [sign, evenProj]
  module

/-- The group with two elements. -/
def signGroup : CompactMatrixQuantumGroup.{0} 1 where
  carrier := ℂ × ℂ
  fund := Matrix.of fun _ _ => sign
  fund_mem_unitary := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ j, Subsingleton.elim i j,
        Matrix.one_apply_eq, Matrix.star_apply, Matrix.of_apply, star_sign, sign_mul_self]
  isUnit_transpose := by
    refine IsUnit.of_mul_eq_one (Matrix.of fun _ _ => sign) ?_
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ j, Subsingleton.elim i j,
      Matrix.one_apply_eq, Matrix.transpose_apply, Matrix.of_apply, sign_mul_self]
  dense_adjoin := by
    refine Dense.mono (fun z _ => ?_) dense_univ
    have hs : sign ∈ StarAlgebra.adjoin ℂ
        (Set.range fun _ : Fin 1 × Fin 1 => sign) :=
      StarAlgebra.subset_adjoin ℂ _ ⟨(0, 0), rfl⟩
    have hz : z = ((z.1 + z.2) / 2) • (1 : ℂ × ℂ) + ((z.1 - z.2) / 2) • sign := by
      ext <;> simp [sign] <;> ring
    rw [hz]
    exact add_mem (SMulMemClass.smul_mem _ (one_mem _)) (SMulMemClass.smul_mem _ hs)
  comul := signComul
  comul_fund i j := by
    rw [Fintype.sum_subsingleton _ j]
    exact signComul_sign

end CompactMatrixQuantumGroup.Witnesses
