/-
The module functors from a monoidal category to a module category.
-/
import Canon.CategoryTheory.Monoidal.Module.Category

/-!
# The module functor of an object

Let a monoidal category `C` act on a category `M`.  As a homomorphism of modules from a ring to a
module over it is determined by the image of the unit, a module functor from `C` to `M` is
determined by its value at the unit object: it is isomorphic to the functor `c ↦ c ⊙ₗ m`, where
`m` is this value.

## Main definition

* `Published3.objectModuleFunctor C M`: the functor that sends an object `m` of `M` to the module
  functor `c ↦ c ⊙ₗ m`.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The functor `M ⥤ Fun_C(C, M)` that sends an object `m` of the module category `M` to the
**module functor** `c ↦ c ⊙ₗ m` from the regular module category `C`, whose structure isomorphisms
`(c ⊗ c') ⊙ₗ m ≅ c ⊙ₗ (c' ⊙ₗ m)` are the associativity constraints of the action.  A morphism `f`
goes to the transformation with the components `c ⊴ₗ f`.  It is an equivalence of categories, with
the inverse `F ↦ F (𝟙_ C)`.

See more: egno-tensor-categories p.172
See more: dsps-dualizable-tensor-categories p.50
Convention: `C` is any monoidal category and `M` any module category over it; the functors need not be exact. -/
def objectModuleFunctor : M ⥤ ModuleFunctor C C M where
  obj m := ⟨actionRight C m⟩
  map f := ⟨{ app := fun c => c ⊴ₗ f, naturality := fun _ _ g => (action_exchange g f).symm },
    fun c c' => by
      show (c ⊗ c') ⊴ₗ f ≫ (αₗ c c' _).hom = (αₗ c c' _).hom ≫ c ⊴ₗ c' ⊴ₗ f
      simp⟩
  map_id m := ModuleFunctor.hom_ext (NatTrans.ext (funext fun c => actionHomRight_id c m))
  map_comp f g := ModuleFunctor.hom_ext
    (NatTrans.ext (funext fun c => actionHomRight_comp c f g))

end Published3
