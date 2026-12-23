import Canon.Skein.Representation.SmallSurface


noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.SmallSurfaceWidening.TorusEigen

open Skein.PuncturedSquareTorus

def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem eigenvalue_unitI_one : Kauffman.PuncturedSquareTorus.eigenvalue unitI 1 1 = -2 := by
  have h2 : Complex.I ^ (2 : ℤ) = -1 := by rw [zpow_two, Complex.I_mul_I]
  simp only [Kauffman.PuncturedSquareTorus.eigenvalue, unitI, Units.val_mk0, Units.val_one,
    mul_one, one_mul, inv_one, zpow_neg, h2]
  norm_num

theorem eigenspace_unitI_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂} [Fact (Module.finrank ℝ E₂ = 2)]
    [ChartedSpace H₂ PuncturedSquareTorus] [IsManifold IF ∞ PuncturedSquareTorus]
    {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (PuncturedSquareTorus × Ioo (-1 : ℝ) 1)}
    (ρ : Kauffman.SkeinAlgebra PuncturedSquareTorus o ℂ unitI →ₐ[ℂ] Module.End ℂ E)
    (X₃ : Kauffman.curveSkeins o ℂ unitI curveX3) :
    Kauffman.PuncturedSquareTorus.eigenspace ρ X₃ 1 1 = (ρ X₃).eigenspace (-2) := by
  rw [Kauffman.PuncturedSquareTorus.eigenspace, eigenvalue_unitI_one]

theorem choice_at_one_not_admissible (N : ℕ) (t₃ : ℂ)
    (h : ((1 : ℂˣ) : ℂ) ^ (N : ℤ) + ((1 : ℂˣ) : ℂ) ^ (-(N : ℤ)) = t₃) :
    ¬(t₃ ≠ 2 ∧ t₃ ≠ -2) := by
  rintro ⟨h2, -⟩
  apply h2
  rw [← h, Units.val_one, one_zpow, one_zpow]
  norm_num

end Skein.SmallSurfaceWidening.TorusEigen
