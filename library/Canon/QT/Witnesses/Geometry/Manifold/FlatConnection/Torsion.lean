import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Geometry.Manifold.FlatConnection.Torsion.Sanity
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.FlatConnection.Torsion

open LieGroup

/-- The constant connection `A = dx ⊗ 1` on `ℝ`, valued in the Lie algebra `ℝ` of `ℝˣ`. -/
def dxConnection : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  fun _ ↦ ContinuousLinearMap.id ℝ ℝ

/-- The constant connection `dx ⊗ 1` on `ℝ` is flat. -/
theorem isFlatConnection_dxConnection :
    IsSmoothForm 𝓘(ℝ, ℝ)
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (dxConnection x)) ∧
      ∀ x v w, curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) dxConnection x v w = 0 :=
  ⟨(isSmoothForm_modelSpace_iff _).2 (by unfold dxConnection; exact contDiff_const),
    fun x v w ↦ curvatureForm_real 𝓘(ℝ, ℝ) _ x v w⟩

/-- The linear path `A_t = t · (dx ⊗ 1)` of connections on `ℝ` for the Lie group `ℝˣ`, from
the trivial connection `A_0 = 0` to the flat connection `A_1 = dx ⊗ 1`. -/
def linearConnectionPath : ConnectionPath 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) dxConnection where
  toFun t _ := (t : ℝ) • ContinuousLinearMap.id ℝ ℝ
  source := by
    funext x
    rw [Set.Icc.coe_zero, zero_smul]
    rfl
  target := by
    funext x
    simp [dxConnection]
  isSmoothForm _ := (isSmoothForm_modelSpace_iff _).2 contDiff_const
  continuousOn x := by
    simp only [formInChartFin_modelSpace]
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (0 : Fin 1)).continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
        continuous_const)).continuousOn
  isFlatConnection_target := isFlatConnection_dxConnection

/-- The path `linearConnectionPath` is not constant: `A_1 ≠ A_0`. -/
theorem linearConnectionPath_one_ne_zero :
    linearConnectionPath.toFun 1 ≠ linearConnectionPath.toFun 0 := by
  intro h
  have := congrArg (fun f : ∀ x : ℝ, ℝ →L[ℝ] ℝ ↦ f 0 1) h
  simp [linearConnectionPath] at this

end QT.Witnesses.Geometry.Manifold.FlatConnection.Torsion
