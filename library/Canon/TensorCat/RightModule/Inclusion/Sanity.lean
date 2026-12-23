import Canon.TensorCat.RightModule.Inclusion

/-!
# Tests for the monoidal inclusion of local modules

The tensorator of the inclusion carries the projection of right modules to that of local modules.
-/

namespace TensorCat

namespace LocalMod

open CategoryTheory MonoidalCategory BraidedCategory Limits RightMod

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The inclusion of local modules is strictly compatible with the projections. -/
theorem toRightMod_μ (M N : LocalMod A) :
    RightMod.tensorπ ((LocalMod.toRightMod A).obj M) ((LocalMod.toRightMod A).obj N) ≫
        (Functor.LaxMonoidal.μ (LocalMod.toRightMod A) M N).1 = LocalMod.tensorπ M N :=
  Category.comp_id _

end LocalMod

end TensorCat
