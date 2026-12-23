/-
The equivariantization of a category with a group action, as a category.
-/
import Canon.TensorCat.EquivariantObject
import Mathlib.CategoryTheory.Category.Cat

/-!
# The equivariantization as a category

For an action `T` of a group `G` on a category `C`, the equivariantization `C^G` is the
category of the `G`-equivariant objects `TensorCat.EquivariantObject T`, with the morphisms of
`C` that commute with the structure isomorphisms.

## Main definitions

* `TensorCat.equivariantizationCat`: the category `C^G`, as an object of `CategoryTheory.Cat`.
* `TensorCat.equivariantizationCatForget`: the functor from `C^G` to `C` that forgets the
  structure isomorphisms.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- The equivariantization `C^G` of a category `C` with an action `T` of a group `G`: the
category whose objects are the `G`-equivariant objects `(X, u)` and whose morphisms from
`(X, u)` to `(Y, v)` are the morphisms `f : X ⟶ Y` of `C` such that `f ∘ u_g = v_g ∘ F_g(f)`
for every `g`, with the identities and the composition of `C`.

See more: dgno-braided-fusion-i p.34
See more: dgno-braided-fusion-i p.33
Convention: `G` is any group and `C` any category: the group need not be finite and no linear structure on `C` is used. -/
def equivariantizationCat (T : CategoryGroupAction G C) : Cat.{v, max u v w} where
  α := EquivariantObject T
  str :=
    { Hom := fun X Y =>
        {f : X.obj ⟶ Y.obj // ∀ g : G, (X.u g).hom ≫ f = (T.F g).map f ≫ (Y.u g).hom}
      id := fun X => ⟨𝟙 X.obj, fun g => by
        rw [Category.comp_id, Functor.map_id, Category.id_comp]⟩
      comp := fun f f' => ⟨f.1 ≫ f'.1, fun g => by
        rw [← Category.assoc, f.2, Category.assoc, f'.2, Functor.map_comp, Category.assoc]⟩
      id_comp := fun _ => Subtype.ext (Category.id_comp _)
      comp_id := fun _ => Subtype.ext (Category.comp_id _)
      assoc := fun _ _ _ => Subtype.ext (Category.assoc _ _ _) }

/-- The functor from the equivariantization `C^G` to `C` that sends an equivariant object to
its underlying object and a morphism to its underlying morphism of `C`. -/
def equivariantizationCatForget (T : CategoryGroupAction G C) : equivariantizationCat T ⥤ C where
  obj X := EquivariantObject.obj X
  map f := Subtype.val f

end TensorCat
