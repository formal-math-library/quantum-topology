/-
The dual category of a module category with the opposite composition.
-/
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.ModuleEnd

/-!
# The dual category with opposite composition

For a linear monoidal category `C` acting bilinearly on a linear category `M`, the module
endofunctors of `M` form the dual category with `F ⊗ G = F ∘ G`. With the opposite composition,
`F ⊗ G = G ∘ F`, they form the category that is equivalent to `C` when `M` is `C` itself; this
is the category that categorical Morita equivalence compares with.

* `TensorCat.oppositeDualCat k C M`: this linear monoidal category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The category `(C*_M)^op` of `C`-module endofunctors of `M` with opposite composition: a
`k`-linear monoidal category whose objects are the module endofunctors of `M`
(`TensorCat.ModuleEnd`), whose morphisms are the natural transformations of module functors,
with objectwise sums and scalar multiples, whose tensor product is `F ⊗ G = G ∘ F` (first `F`,
then `G`) and whose unit object is the identity functor. It is the monoidal opposite of
`TensorCat.ModuleEnd k C M`.

Convention: `C` is any `k`-linear monoidal category and `M` any linear category with a bilinear action, where the source has fusion categories and indecomposable semisimple module categories; module functors are linear and right exact, which for semisimple `M` is every linear one.

See more: eno-weakly-group-theoretical p.4 -/
def oppositeDualCat : LinearMonoidalCat k :=
  have hp : MonoidalPreadditive (ModuleEnd k C M)ᴹᵒᵖ :=
    { whiskerLeft_zero := fun {X Y Z} => Quiver.Hom.unmop_inj
        (MonoidalPreadditive.zero_whiskerRight (X := X.unmop) (Y := Y.unmop) (Z := Z.unmop))
      zero_whiskerRight := fun {X Y Z} => Quiver.Hom.unmop_inj
        (MonoidalPreadditive.whiskerLeft_zero (X := X.unmop) (Y := Y.unmop) (Z := Z.unmop))
      whiskerLeft_add := fun f g => Quiver.Hom.unmop_inj
        (MonoidalPreadditive.add_whiskerRight f.unmop g.unmop)
      add_whiskerRight := fun f g => Quiver.Hom.unmop_inj
        (MonoidalPreadditive.whiskerLeft_add f.unmop g.unmop) }
  { carrier := (ModuleEnd k C M)ᴹᵒᵖ
    monoidalPreadditiveB := hp
    monoidalLinear :=
      { whiskerLeft_smul := fun X {_ _} r f => Quiver.Hom.unmop_inj
          (MonoidalLinear.smul_whiskerRight r f.unmop X.unmop)
        smul_whiskerRight := fun r {_ _} f X => Quiver.Hom.unmop_inj
          (MonoidalLinear.whiskerLeft_smul X.unmop r f.unmop) } }

/-- The functor that reads an object of `(C*_M)^op` as the module endofunctor that it is, and a
morphism as the morphism of module endofunctors that it is. -/
def oppositeDualCat.toModuleEnd : oppositeDualCat k C M ⥤ ModuleEnd k C M where
  obj F := F.unmop
  map f := f.unmop

end TensorCat
