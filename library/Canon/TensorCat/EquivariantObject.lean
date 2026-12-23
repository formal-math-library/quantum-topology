/-
Equivariant objects for an action of a group on a category.
-/
import Canon.TensorCat.CategoryGroupAction

/-!
# Equivariant objects

Let `T` be an action of a group `G` on a category `C`, with functors `F_g` and composition
isomorphisms `γ_{g,h} : F_g ∘ F_h ≅ F_{gh}`. A `G`-equivariant object is an object `X` of `C`
with isomorphisms `u_g : F_g X ≅ X` such that `u_{gh} ∘ γ_{g,h}(X) = u_g ∘ F_g(u_h)`, and a
morphism of equivariant objects is a morphism of `C` that commutes with the isomorphisms
`u_g`.

## Main definitions

* `TensorCat.EquivariantObject T`: the `G`-equivariant objects for the action `T`.
* `TensorCat.EquivariantObject.Hom X Y`: the morphisms of equivariant objects from `X` to `Y`.
* `TensorCat.EquivariantObject.category`: the category of equivariant objects, with the
  identities and the composition of `C`.

For an action on a monoidal category by monoidal functors, see `TensorCat.Equivariant`.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- A `G`-equivariant object for the action `T` of the group `G` on the category `C`: an object
`obj` of `C` and, for every `g`, an isomorphism `u g` from `(T.F g).obj obj` to `obj`, such that
for all `g, h` the two morphisms from `(T.F g).obj ((T.F h).obj obj)` to `obj` agree: `γ g h`
at `obj` followed by `u (g * h)`, and `T.F g` applied to `u h` followed by `u g`. The group
need not be finite, and the category need not be linear or idempotent complete.

See more: dgno-braided-fusion-i p.34
See more: egno-tensor-categories p.52
See more: dgno-braided-fusion-i p.34 -/
structure EquivariantObject (T : CategoryGroupAction G C) where
  /-- The underlying object. -/
  obj : C
  /-- The isomorphism from the translate by `g` of the object to the object. -/
  u (g : G) : (T.F g).obj obj ≅ obj
  /-- Compatibility of the isomorphisms `u` with the composition isomorphisms of the action. -/
  comm (g h : G) :
    (T.γ g h).hom.app obj ≫ (u (g * h)).hom = (T.F g).map (u h).hom ≫ (u g).hom

namespace EquivariantObject

variable {T : CategoryGroupAction G C}

/-- A morphism of equivariant objects from `X` to `Y`: a morphism `hom` of `C` between the
underlying objects such that, for every `g`, the isomorphism `u g` of `X` followed by `hom` is
`T.F g` applied to `hom` followed by the isomorphism `u g` of `Y`.

See more: dgno-braided-fusion-i p.34 -/
@[ext]
structure Hom (X Y : EquivariantObject T) where
  /-- The underlying morphism of `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- The morphism commutes with the structure isomorphisms. -/
  comm (g : G) : (X.u g).hom ≫ hom = (T.F g).map hom ≫ (Y.u g).hom

/-- The category of equivariant objects: identities and composition are those of `C`. -/
instance category : Category (EquivariantObject T) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun g => by rw [Category.comp_id, Functor.map_id, Category.id_comp]⟩
  comp f f' := ⟨f.hom ≫ f'.hom, fun g => by
    rw [← Category.assoc, f.comm, Category.assoc, f'.comm, Functor.map_comp, Category.assoc]⟩

@[ext]
theorem hom_ext {X Y : EquivariantObject T} {f f' : X ⟶ Y} (h : f.hom = f'.hom) : f = f' :=
  Hom.ext h

@[simp]
theorem id_hom (X : EquivariantObject T) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj :=
  rfl

@[simp]
theorem comp_hom {X Y Z : EquivariantObject T} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (f ≫ f').hom = f.hom ≫ f'.hom :=
  rfl

end EquivariantObject

end TensorCat
