import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Data.Rat.Defs

open TensorProduct

namespace HopfAlgebraFiniteTypeWidening.FreeAlgebraGenerators

theorem comul_ι_three_mul_ι_five :
    (FreeAlgebra.instBialgebra ℚ ℕ).comul (FreeAlgebra.ι ℚ 3 * FreeAlgebra.ι ℚ 5) =
      (FreeAlgebra.ι ℚ 3 * FreeAlgebra.ι ℚ 5) ⊗ₜ[ℚ] 1 + FreeAlgebra.ι ℚ 3 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ 5 +
        FreeAlgebra.ι ℚ 5 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ 3 +
          1 ⊗ₜ[ℚ] (FreeAlgebra.ι ℚ 3 * FreeAlgebra.ι ℚ 5) := by
  have hc : ∀ n : ℕ, (FreeAlgebra.instBialgebra ℚ ℕ).comul (FreeAlgebra.ι ℚ n) =
      FreeAlgebra.ι ℚ n ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ n :=
    fun n ↦ FreeAlgebra.lift_ι_apply _ n
  rw [Bialgebra.comul_mul, hc, hc]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

theorem not_finite_nat : ¬ Finite ℕ := not_finite_iff_infinite.mpr inferInstance

theorem comul_ι_fin_two :
    Finite (Fin 2) ∧ (FreeAlgebra.instBialgebra ℚ (Fin 2)).comul (FreeAlgebra.ι ℚ 0) =
      FreeAlgebra.ι ℚ 0 ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ 0 :=
  ⟨inferInstance, FreeAlgebra.lift_ι_apply _ _⟩

end HopfAlgebraFiniteTypeWidening.FreeAlgebraGenerators
