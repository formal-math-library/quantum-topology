/-
Separable left and right module categories and separable bimodule categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.RightModuleCategory
import Canon.TensorCat.SeparableAlgebra
import Canon.TensorCat.TC.Cells

/-!
# Separable module categories

An algebra `A` of a monoidal category `C` gives a left module category over `C`, the category of
right modules over `A`, on which `C` acts by tensoring on the left. Module categories of this form
for a separable algebra are called separable; likewise on the other side, with left modules over a
separable algebra.

* `Published3.IsSeparableLeftModuleCategory k C M`: the left module category `M` is separable.
* `Published3.IsSeparableRightModuleCategory k D M`: the right module category `M` is separable.
* `Published3.IsSeparableBimoduleCategory M`: the finite bimodule category `M` is separable on
  both sides.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe w v u v₁ u₁ v₂ u₂

section Sides

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (M : Type u₂)
  [Category.{v₂} M] [Preadditive M] [Linear k M]

/-- A left module category `M` over the linear monoidal category `C` is **separable** when it is
equivalent, as a module category, to the category of right modules over a separable algebra `A` of
`C`, on which `C` acts by tensoring on the left.

Convention: `C` is any linear monoidal category, where the source takes a semisimple finite tensor category, and `M` is not assumed finite.

See more: dsps-dualizable-tensor-categories p.53 -/
def IsSeparableLeftModuleCategory [MonoidalLeftAction C M] : Prop :=
  ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsModuleEquivalent k C M (RightMod A.X)

/-- A right module category `M` over the linear monoidal category `C` is **separable** when it is
equivalent, as a module category, to the category of left modules over a separable algebra `B` of
`C`, on which `C` acts by tensoring on the right.

Convention: `C` is any linear monoidal category, where the source takes a semisimple finite tensor category, and `M` is not assumed finite.

See more: dsps-dualizable-tensor-categories p.53 -/
def IsSeparableRightModuleCategory [MonoidalRightAction C M] : Prop :=
  ∃ B : Mon C, IsSeparableAlgebra B.X ∧ IsRightModuleEquivalent k C M (Mod C B.X)

end Sides

/-- A finite bimodule category `M` between the finite tensor categories `C` and `D` is
**separable** when it is separable as a left module category over `C` and as a right module
category over `D`.

Convention: `C` and `D` are any finite tensor categories, where the source takes semisimple ones.

See more: dsps-dualizable-tensor-categories p.53 -/
def IsSeparableBimoduleCategory {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k C D) : Prop :=
  IsSeparableLeftModuleCategory k C.carrier M.carrier ∧
    IsSeparableRightModuleCategory k D.carrier M.carrier

end Published3
