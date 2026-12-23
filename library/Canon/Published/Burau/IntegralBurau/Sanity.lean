import Canon.Braid.ExponentSum
import Canon.Published.Burau.IntegralBurau
import Canon.Lemmas.Braid.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Tests of the integral Burau representation
-/

namespace Published.Burau

open LaurentPolynomial Matrix ModularGroup Braid.BraidGroup

/-- The matrix of a generator is its reduced Burau matrix at `t = -1`. -/
theorem integralBurau_σ (m : ℕ) (i : Fin (m - 1)) :
    (integralBurau m (σ i)).1 =
      (Burau.reducedGeneratorMatrix m i).map (eval₂ (RingHom.id ℤ) (-1)) := by
  change (Burau.reducedBurau m (σ i)).val.map _ = _
  rw [Burau.reducedBurau, lift_σ, IsUnit.unit_spec]

/-- On three strands the first generator goes to the inverse of `T * S * T`. -/
theorem integralBurau_three_σ_zero :
    integralBurau 3 (σ (0 : Fin 2)) = (T * S * T)⁻¹ := by
  refine Subtype.ext ((integralBurau_σ 3 _).trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Burau.reducedGeneratorMatrix, ModularGroup.coe_S, ModularGroup.coe_T]

/-- On three strands the second generator goes to `T`. -/
theorem integralBurau_three_σ_one : integralBurau 3 (σ (1 : Fin 2)) = T := by
  refine Subtype.ext ((integralBurau_σ 3 _).trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Burau.reducedGeneratorMatrix, ModularGroup.coe_T]

/-- On three strands the integral Burau representation is onto `SL(2, ℤ)`. -/
theorem integralBurau_three_surjective : Function.Surjective (integralBurau 3) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  have hT : T ∈ (integralBurau 3).range := ⟨_, integralBurau_three_σ_one⟩
  rintro _ (rfl | rfl)
  · have h : T⁻¹ * (T * S * T) * T⁻¹ = S := by group
    rw [SetLike.mem_coe, ← h]
    refine mul_mem (mul_mem (inv_mem hT) ?_) (inv_mem hT)
    rw [← inv_mem_iff]
    exact ⟨_, integralBurau_three_σ_zero⟩
  · exact hT

/-- On three strands the full twist goes to `-1`. -/
theorem integralBurau_three_fullTwist :
    (integralBurau 3 ((σ (0 : Fin 2) * σ (1 : Fin 2)) ^ 3)).1 = -1 := by
  have h : (((T * S * T)⁻¹ * T) ^ 3).1 = -1 := by decide +kernel
  rw [map_pow, map_mul, integralBurau_three_σ_zero, integralBurau_three_σ_one]
  exact h

/-- On three strands the integral Burau representation is not faithful: the square of the full twist
is in its kernel. -/
theorem not_injective_integralBurau_three : ¬ Function.Injective (integralBurau 3) := by
  intro h
  have h1 : ((σ (0 : Fin 2) * σ (1 : Fin 2)) ^ 3) ^ 2 = (1 : Braid.BraidGroup 3) := by
    refine h (Subtype.ext ?_)
    rw [map_pow, map_one, SpecialLinearGroup.coe_pow, integralBurau_three_fullTwist]
    simp
  have h2 := congrArg (fun g => Multiplicative.toAdd (exponentSum 3 g)) h1
  simp [exponentSum] at h2

end Published.Burau
