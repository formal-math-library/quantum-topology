import Canon.TensorCat.RightModule.Iso

/-!
# Local modules as right modules

The inclusion of the category `TensorCat.LocalMod A` of local modules over an algebra `A` of a
braided monoidal category in the category `TensorCat.RightMod A` of all right modules.

## Main definitions

* `TensorCat.LocalMod.toRightMod A`: the inclusion of local modules.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace LocalMod

variable [BraidedCategory C]

/-- The inclusion of the category of local modules in the category of all right modules: a
local module is sent to the same object with the same action, a module map to itself. -/
def toRightMod (A : C) [MonObj A] : LocalMod A ⥤ RightMod A where
  obj M := ⟨M.X, M.act, M.act_one, M.act_mul⟩
  map f := ⟨f.1, f.2⟩

instance toRightMod_additive (A : C) [MonObj A] [Preadditive C] [MonoidalPreadditive C] :
    (toRightMod A).Additive where
  map_add := rfl

instance toRightMod_linear (k : Type w) [Semiring k] (A : C) [MonObj A] [Preadditive C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] :
    (toRightMod A).Linear k where
  map_smul _ _ := rfl

end LocalMod

end TensorCat
