/-
Maps from free modules that absorb the monodromy.
-/
import Canon.TensorCat.RightModule

/-!
# Maps from free modules that absorb the monodromy

Let `A` be an algebra in a braided monoidal category.  The double braiding of an object `X` with
`A` is an automorphism of the object `X ⊗ A` that underlies the free right `A`-module on `X`.

## Main definitions

* `Published5.FreeModule.AbsorbsMonodromy f`: the map of modules `f` from a free module does not
  change if the double braiding precedes it.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- A map `f : X ⊗ A ⟶ M` of right `A`-modules from the free module on `X` *absorbs the
monodromy* of `X` with `A` if preceding it by the double braiding `X ⊗ A ⟶ A ⊗ X ⟶ X ⊗ A` gives
`f` again.  For the action `M ⊗ A ⟶ M` of a module `M`, which is a map from the free module on
the object `M`, this is the condition that the module `M` is dyslectic, also called local.

See more: dmno-witt-group-non p.13
See more: kirillov-ostrik-ade p.8
Convention: the sources ask this of the action of a module; here it is asked of any map of modules from a free module. -/
def FreeModule.AbsorbsMonodromy {X : C} {M : TensorCat.RightMod A}
    (f : TensorCat.RightMod.free A X ⟶ M) : Prop :=
  (β_ X A).hom ≫ (β_ A X).hom ≫ f.1 = f.1

end Published5
