/-
The dual category of an indecomposable semisimple module category is fusion: proof.
-/
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.GroupTheoretical.ModuleEndFusion
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.DualFusion.Statements

/-!
# The dual of a fusion category

Proof of `TensorCat.isFusion_dualTensorCat`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Proof of `TensorCat.isFusion_dualTensorCat`.

Route: the monoidal opposite of the dual category is fusion by
`FullCentre.isFusion_moduleEnd_mop`, so the dual category is; a fusion category has a simple
unit, and additive functors out of a semisimple category are right exact. -/
theorem isFusion_dualTensorCat_proved [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [IsFiniteAbelian k M] [IsSemisimple M] (hM : IsIndecomposableModuleCategory C M) :
    (∀ (F : M ⥤ M) [F.Additive] [F.Linear k], PreservesFiniteColimits F) ∧
      IsFusion k (dualTensorCat k C M) ∧ Simple (𝟙_ (dualTensorCat k C M)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have := FullCentre.isFusion_moduleEnd_mop k C M hM
  have hfus : IsFusion k (dualTensorCat k C M) := GroupTheoretical.isFusion_moduleEnd_of_mop
  have : HasKernels (dualTensorCat k C M) := IsLocallyFinite.hasKernels k _
  exact ⟨fun F _ _ => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F,
    hfus, IsFusion.simple_unit k _⟩

end TensorCat
