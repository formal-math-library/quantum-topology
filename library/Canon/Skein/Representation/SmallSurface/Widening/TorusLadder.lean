import Canon.Skein.Representation.SmallSurface


noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.SmallSurfaceWidening.TorusLadder

open Skein.PuncturedSquareTorus

def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

section Ladder

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂} [Fact (Module.finrank ℝ E₂ = 2)]
  [ChartedSpace H₂ PuncturedSquareTorus] [IsManifold IF ∞ PuncturedSquareTorus]
  {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (PuncturedSquareTorus × Ioo (-1 : ℝ) 1)}
  (ρ : Kauffman.SkeinAlgebra PuncturedSquareTorus o ℂ unitI →ₐ[ℂ] Module.End ℂ E)
  (X₁ : Kauffman.curveSkeins o ℂ unitI curveX1) (X₂ : Kauffman.curveSkeins o ℂ unitI curveX2)

theorem upOperator_unitI_one :
    Kauffman.PuncturedSquareTorus.upOperator ρ X₁ X₂ 1 1 = Complex.I • ρ X₁ + ρ X₂ := by
  have h2 : Complex.I ^ (2 * 1 : ℤ) = -1 := by rw [mul_one, zpow_two, Complex.I_mul_I]
  have hA : ((unitI : ℂˣ) : ℂ) = Complex.I := rfl
  rw [Kauffman.PuncturedSquareTorus.upOperator, hA, Units.val_one, h2,
    one_mul, neg_smul, one_smul, sub_neg_eq_add]

theorem downOperator_unitI_one :
    Kauffman.PuncturedSquareTorus.downOperator ρ X₁ X₂ 1 1 = Complex.I • ρ X₁ + ρ X₂ := by
  have h2 : Complex.I ^ (-(2 * 1) : ℤ) = -1 := by
    rw [mul_one, zpow_neg, zpow_two, Complex.I_mul_I, inv_neg, inv_one]
  have hA : ((unitI : ℂˣ) : ℂ) = Complex.I := rfl
  rw [Kauffman.PuncturedSquareTorus.downOperator, hA, Units.val_one, inv_one,
    h2, one_mul, neg_smul, one_smul, sub_neg_eq_add]

end Ladder

theorem choice_at_one_not_admissible (N : ℕ) (t₃ : ℂ)
    (h : ((1 : ℂˣ) : ℂ) ^ (N : ℤ) + ((1 : ℂˣ) : ℂ) ^ (-(N : ℤ)) = t₃) :
    ¬(t₃ ≠ 2 ∧ t₃ ≠ -2) := by
  rintro ⟨h2, -⟩
  apply h2
  rw [← h, Units.val_one, one_zpow, one_zpow]
  norm_num

end Skein.SmallSurfaceWidening.TorusLadder
