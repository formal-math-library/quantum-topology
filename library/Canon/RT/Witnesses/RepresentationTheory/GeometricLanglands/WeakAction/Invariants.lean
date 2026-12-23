import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Invariants
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Pi

open CategoryTheory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.Invariants

/-- The coaction comonad `M ↦ M ⊗_ℚ O(K) = (K → M)` of the finite group `K = Perm Bool` on the
`ℚ`-linear abelian category `Vect_ℚ = ModuleCat ℚ`, with `δ` from the comultiplication of
`O(K) = ℚ^K`, `ε` from its counit and the point from its unit (Zhu, §5.5, p. 76, with
`E = ℚ`, `C = Vect_ℚ`). -/
def vectPermCoaction : CoactionComonad (ModuleCat.{0} ℚ) where
  obj M := ModuleCat.of ℚ (Equiv.Perm Bool → M)
  map f := ModuleCat.ofHom (LinearMap.compLeft f.hom (Equiv.Perm Bool))
  ε := { app M := ModuleCat.ofHom (LinearMap.proj (R := ℚ) (φ := fun _ : Equiv.Perm Bool => M) 1) }
  δ := { app M := ModuleCat.ofHom (LinearMap.pi fun g => LinearMap.pi fun h =>
    LinearMap.proj (R := ℚ) (φ := fun _ : Equiv.Perm Bool => M) (h * g)) }
  point := { app M := ModuleCat.ofHom (LinearMap.pi fun _ : Equiv.Perm Bool => LinearMap.id) }
  coassoc _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun g => funext fun h => ?_)
    refine funext fun k => ?_
    exact congrArg φ (mul_assoc k h g)
  left_counit _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun h => ?_)
    exact congrArg φ (mul_one h)
  right_counit _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun g => ?_)
    exact congrArg φ (one_mul g)
  point_ε _ := rfl
  point_δ _ := rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.Invariants
