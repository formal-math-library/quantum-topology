import Canon.Skein.Representation.SmallSurface


noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.SmallSurfaceWidening.SphereEigen

open Skein.FourPuncturedPillowcase

def unitTwo : ℂˣ := Units.mk0 2 two_ne_zero

theorem eigenvalue_unitTwo_one :
    Kauffman.FourPuncturedPillowcase.eigenvalue unitTwo 1 1 = 257 / 16 := by
  norm_num [Kauffman.FourPuncturedPillowcase.eigenvalue, unitTwo]

theorem eigenspace_unitTwo_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂} [Fact (Module.finrank ℝ E₂ = 2)]
    [ChartedSpace H₂ FourPuncturedPillowcase] [IsManifold IF ∞ FourPuncturedPillowcase]
    [SecondCountableTopology FourPuncturedPillowcase]
    {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (FourPuncturedPillowcase × Ioo (-1 : ℝ) 1)}
    (ρ : Kauffman.SkeinAlgebra FourPuncturedPillowcase o ℂ unitTwo →ₐ[ℂ] Module.End ℂ E)
    (X₃ : Kauffman.curveSkeins o ℂ unitTwo curveX3) :
    Kauffman.FourPuncturedPillowcase.eigenspace ρ X₃ 1 1 = (ρ X₃).eigenspace (257 / 16) := by
  rw [Kauffman.FourPuncturedPillowcase.eigenspace, eigenvalue_unitTwo_one]

theorem choice_at_one_not_admissible (N : ℕ) (t₃ : ℂ)
    (h : ((1 : ℂˣ) : ℂ) ^ (N : ℤ) + ((1 : ℂˣ) : ℂ) ^ (-(N : ℤ)) = t₃) :
    ¬(t₃ ≠ 2 ∧ t₃ ≠ -2) := by
  rintro ⟨h2, -⟩
  apply h2
  rw [← h, Units.val_one, one_zpow, one_zpow]
  norm_num

end Skein.SmallSurfaceWidening.SphereEigen
