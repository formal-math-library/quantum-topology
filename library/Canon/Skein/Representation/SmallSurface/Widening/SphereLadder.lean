import Canon.Skein.Representation.SmallSurface


noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.SmallSurfaceWidening.SphereLadder

open Skein.FourPuncturedPillowcase

def unitTwo : ℂˣ := Units.mk0 2 two_ne_zero

theorem beta_unitTwo_one :
    Kauffman.FourPuncturedPillowcase.betaPlus unitTwo 1 ![1, 2, 3, 4] 0 = 268 / 15 ∧
      Kauffman.FourPuncturedPillowcase.betaMinus unitTwo 1 ![1, 2, 3, 4] 0 = 268 / 15 := by
  simp only [Kauffman.FourPuncturedPillowcase.betaPlus,
    Kauffman.FourPuncturedPillowcase.betaMinus, unitTwo, Units.val_mk0, Units.val_one, punctureQ,
    Matrix.cons_val, mul_zero, zero_add, zero_sub]
  norm_num

section Ladder

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂} [Fact (Module.finrank ℝ E₂ = 2)]
  [ChartedSpace H₂ FourPuncturedPillowcase] [IsManifold IF ∞ FourPuncturedPillowcase]
  [SecondCountableTopology FourPuncturedPillowcase]
  {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (FourPuncturedPillowcase × Ioo (-1 : ℝ) 1)}
  (ρ : Kauffman.SkeinAlgebra FourPuncturedPillowcase o ℂ unitTwo →ₐ[ℂ] Module.End ℂ E)
  (X₁ : Kauffman.curveSkeins o ℂ unitTwo curveX1) (X₂ : Kauffman.curveSkeins o ℂ unitTwo curveX2)

theorem upOperator_unitTwo_one :
    Kauffman.FourPuncturedPillowcase.upOperator ρ X₁ X₂ 1 ![1, 2, 3, 4] 0 =
      (4 : ℂ) • ρ X₁ - ρ X₂ + algebraMap ℂ _ (268 / 15) := by
  have hA : ((unitTwo : ℂˣ) : ℂ) = 2 := rfl
  rw [Kauffman.FourPuncturedPillowcase.upOperator, beta_unitTwo_one.1, hA, Units.val_one]
  norm_num

theorem downOperator_unitTwo_one :
    Kauffman.FourPuncturedPillowcase.downOperator ρ X₁ X₂ 1 ![1, 2, 3, 4] 0 =
      (4 : ℂ) • ρ X₁ - ρ X₂ + algebraMap ℂ _ (268 / 15) := by
  have hA : ((unitTwo : ℂˣ) : ℂ) = 2 := rfl
  rw [Kauffman.FourPuncturedPillowcase.downOperator, beta_unitTwo_one.2, hA, Units.val_one]
  norm_num

end Ladder

theorem choice_at_one_not_admissible (N : ℕ) (t₃ : ℂ)
    (h : ((1 : ℂˣ) : ℂ) ^ (N : ℤ) + ((1 : ℂˣ) : ℂ) ^ (-(N : ℤ)) = t₃) :
    ¬(t₃ ≠ 2 ∧ t₃ ≠ -2) := by
  rintro ⟨h2, -⟩
  apply h2
  rw [← h, Units.val_one, one_zpow, one_zpow]
  norm_num

end Skein.SmallSurfaceWidening.SphereLadder
