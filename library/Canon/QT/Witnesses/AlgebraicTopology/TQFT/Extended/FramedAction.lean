import Canon.AlgebraicTopology.TQFT.Extended.FramedAction
import Mathlib.Analysis.Complex.Circle

open Bundle ContinuousMap
open scoped Manifold ContDiff

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.FramedAction

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The first standard basis vector `e₀` of `ℝ³`. -/
noncomputable abbrev e₀ : 𝔼 3 := EuclideanSpace.single 0 1

/-- The combed `3`-manifold `ℝ³` with the constant nowhere-vanishing vector field `e₀`.
Catalogue: qt-def-combed-manifold. -/
noncomputable def euclideanThreeCombing : Manifold.Combing 𝓘(ℝ, 𝔼 3) (𝔼 3) where
  toFun _ := e₀
  continuous_toFun := by
    have h : Continuous fun m : 𝔼 3 => ((m, e₀) : ModelProd (𝔼 3) (𝔼 3)) :=
      continuous_id.prodMk continuous_const
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 3)).symm.continuous.comp h
  ne_zero _ := by
    show (e₀ : 𝔼 3) ≠ 0
    simp [e₀]

/-- The circle group `SO(2) = Circle` is an H-space through its group law. -/
noncomputable instance : HSpace Circle := IsTopologicalGroup.toHSpace Circle

/-- Rotation `(g, z) ↦ g z` of the circle `SO(2)` on itself: the `SO(2)`-action on the torsor
of oriented `2`-framings of a point, a homotopy action (its laws hold on the nose).
Catalogue: qt-con-homotopy-action-of-x-on-the-fully-dualizable-objects. -/
noncomputable def circleRotation : HomotopyAction Circle Circle where
  act := ⟨fun p => p.1 * p.2, by fun_prop⟩
  one_act := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id Circle) using 1
    ext y
    exact congrArg (fun z : Circle => (z : ℂ)) (one_mul y)
  mul_act := by
    convert ContinuousMap.Homotopic.refl _ using 1
    ext p
    exact congrArg (fun z : Circle => (z : ℂ)) (mul_assoc p.1 p.2.1 p.2.2).symm

/-- The rotation action is not the trivial one: `-1 ∈ SO(2)` moves `1`. -/
theorem circleRotation_act_ne : circleRotation.act (-1, 1) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num [circleRotation] at this

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.FramedAction

