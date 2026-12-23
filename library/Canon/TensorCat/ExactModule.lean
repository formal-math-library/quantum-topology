/-
Exact module categories.
-/
import Canon.TensorCat.ModuleCategory

/-!
# Exact module categories

`TensorCat.IsExactModule k C M` says that a module category `M` over a `k`-linear monoidal
category `C` is exact: the module product of a projective object of `C` with any object of `M`
is projective. This is the class `TensorCat.IsExactModuleCategory k C M`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A module category `M` over `C`, that is, a locally finite `k`-linear abelian category `M`
with an action of `C` whose module product is bilinear on morphisms and exact in the first
variable, is exact when `P ⊙ₗ m` is a projective object of `M` for every projective object `P`
of `C` and every object `m` of `M`.

Convention: the acting category `C` is any `k`-linear monoidal category, where the source
takes a multitensor category with enough projective objects; outside that setting the source's
condition is used as it stands.

See more: egno-tensor-categories p.155
See more: dsps-dualizable-tensor-categories p.43
See more: egno-tensor-categories p.155 -/
def IsExactModule (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] : Prop :=
  IsModuleCategory k C M ∧ ∀ (P : C) (m : M), Projective P → Projective (P ⊙ₗ m)

end TensorCat
