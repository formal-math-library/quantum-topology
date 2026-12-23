/-
Equivariant objects for a group action on a monoidal category, and their category.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Equivariantization

For an action `T` of a group `G` on a monoidal category `C`, an equivariant object is an
object `X` of `C` with isomorphisms `u_g : T_g X ≅ X` compatible with the isomorphisms
`γ_{g,h}` of the action. The equivariant objects form the equivariantization `C^G`, whose
morphisms are the morphisms of `C` that commute with the `u_g`.

* `TensorCat.Equivariant T`: the type of equivariant objects.
* `TensorCat.Equivariant.category`: the category of equivariant objects.
* `TensorCat.Equivariant.forget T`: the forgetful functor to `C`.
* `TensorCat.Equivariant.isoMk`: isomorphisms of equivariant objects from isomorphisms of the
  underlying objects.
* `TensorCat.Equivariant.preadditive`, `TensorCat.Equivariant.linear`: when `C` is preadditive
  (`k`-linear) and the functors of the action are additive (`k`-linear), so is `Equivariant T`,
  with sums and scalar multiples of morphisms computed in `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An equivariant object for the action `T` of `G` on `C`: an object `obj` of `C` and, for
every `g`, an isomorphism `u g` from `(T.F g).obj obj` to `obj`, such that for all `g, h`
applying `T.F g` to `u h` and then `u g` is the same as `γ g h` at `obj` followed by
`u (g * h)`.

See more: egno-tensor-categories p.52 -/
structure Equivariant (T : GroupAction G C) where
  /-- The underlying object. -/
  obj : C
  /-- The isomorphism from the translate by `g` of the object to the object. -/
  u (g : G) : (T.F g).obj obj ≅ obj
  /-- Compatibility of the isomorphisms `u` with the composition isomorphisms of the action. -/
  comm (g h : G) :
    (T.F g).map (u h).hom ≫ (u g).hom = (T.γ g h).hom.app obj ≫ (u (g * h)).hom

namespace Equivariant

variable {T : GroupAction G C}

/-- A morphism `f` of `C` between the underlying objects of two equivariant objects commutes
with their structure isomorphisms. -/
def IsHom (X Y : Equivariant T) (f : X.obj ⟶ Y.obj) : Prop :=
  ∀ g : G, (T.F g).map f ≫ (Y.u g).hom = (X.u g).hom ≫ f

theorem isHom_id (X : Equivariant T) : IsHom X X (𝟙 X.obj) := fun g => by
  simp

theorem isHom_comp {X Y Z : Equivariant T} {f : X.obj ⟶ Y.obj} {f' : Y.obj ⟶ Z.obj}
    (hf : IsHom X Y f) (hf' : IsHom Y Z f') : IsHom X Z (f ≫ f') := fun g => by
  rw [Functor.map_comp, Category.assoc, hf' g, reassoc_of% hf g]

/-- The category of equivariant objects, the equivariantization of `C` by the action `T`: a
morphism from `X` to `Y` is a morphism `f : X.obj ⟶ Y.obj` of `C` that commutes with the
structure isomorphisms, `(T.F g).map f ≫ (Y.u g).hom = (X.u g).hom ≫ f` for all `g`;
identities and composition are those of `C`.

See more: egno-tensor-categories p.52 -/
instance category : Category (Equivariant T) where
  Hom X Y := {f : X.obj ⟶ Y.obj // IsHom X Y f}
  id X := ⟨𝟙 X.obj, isHom_id X⟩
  comp f f' := ⟨f.1 ≫ f'.1, isHom_comp f.2 f'.2⟩

@[ext]
theorem hom_ext {X Y : Equivariant T} {f f' : X ⟶ Y} (h : f.1 = f'.1) : f = f' :=
  Subtype.ext h

@[simp]
theorem id_val (X : Equivariant T) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj :=
  rfl

@[simp]
theorem comp_val {X Y Z : Equivariant T} (f : X ⟶ Y) (f' : Y ⟶ Z) : (f ≫ f').1 = f.1 ≫ f'.1 :=
  rfl

variable (T) in
/-- The forgetful functor from the equivariantization to `C`. -/
def forget : Equivariant T ⥤ C where
  obj X := X.obj
  map f := f.1

instance : (forget T).Faithful where
  map_injective h := Subtype.ext h

theorem isHom_inv {X Y : Equivariant T} (e : X.obj ≅ Y.obj) (h : IsHom X Y e.hom) :
    IsHom Y X e.inv := fun g => by
  rw [← cancel_epi ((T.F g).map e.hom), ← Functor.map_comp_assoc, e.hom_inv_id,
    reassoc_of% h g, e.hom_inv_id]
  simp

/-- An isomorphism of equivariant objects from an isomorphism of the underlying objects that
commutes with the structure isomorphisms. -/
def isoMk {X Y : Equivariant T} (e : X.obj ≅ Y.obj) (h : IsHom X Y e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, isHom_inv e h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

section Preadditive

variable [Preadditive C] [∀ g, (T.F g).Additive]

theorem isHom_zero (X Y : Equivariant T) : IsHom X Y 0 := fun g => by
  simp

theorem isHom_add {X Y : Equivariant T} {f f' : X.obj ⟶ Y.obj} (hf : IsHom X Y f)
    (hf' : IsHom X Y f') : IsHom X Y (f + f') := fun g => by
  simp [hf g, hf' g]

theorem isHom_neg {X Y : Equivariant T} {f : X.obj ⟶ Y.obj} (hf : IsHom X Y f) :
    IsHom X Y (-f) := fun g => by
  simp [hf g]

/-- The morphisms of `C` that commute with the structure isomorphisms of two equivariant
objects form a subgroup. -/
def homAddSubgroup (X Y : Equivariant T) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | IsHom X Y f}
  add_mem' {f f'} hf hf' := isHom_add (X := X) (Y := Y) (f := f) (f' := f') hf hf'
  zero_mem' := isHom_zero X Y
  neg_mem' {f} hf := isHom_neg (X := X) (Y := Y) (f := f) hf

/-- The additive structure of the equivariantization of a preadditive monoidal category `C`
by an action `T` whose functors are additive: the morphisms of equivariant objects from `X` to
`Y` form a subgroup of the morphisms of `C` between the underlying objects, so the sum of two
of them, the zero morphism and the negative of a morphism are those of `C`. It is the additive
structure for which the forgetful functor to `C` is additive.

See more: standard textbooks -/
instance preadditive : Preadditive (Equivariant T) where
  homGroup X Y := (homAddSubgroup X Y).toAddCommGroup
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

end Preadditive

section Linear

variable (k : Type w') [Semiring k] [Preadditive C] [Linear k C] [∀ g, (T.F g).Additive]
  [∀ g, (T.F g).Linear k]

omit [∀ g, (T.F g).Additive] in
theorem isHom_smul {X Y : Equivariant T} (a : k) {f : X.obj ⟶ Y.obj} (hf : IsHom X Y f) :
    IsHom X Y (a • f) := fun g => by
  simp [hf g, Functor.map_smul]

/-- The morphisms of `C` that commute with the structure isomorphisms of two equivariant
objects form a `k`-submodule. -/
def homSubmodule (X Y : Equivariant T) : Submodule k (X.obj ⟶ Y.obj) where
  toAddSubmonoid := (homAddSubgroup X Y).toAddSubmonoid
  smul_mem' a f hf := isHom_smul k (X := X) (Y := Y) a (f := f) hf

/-- The `k`-linear structure of the equivariantization of a `k`-linear monoidal category `C`
by an action `T` whose functors are `k`-linear: the morphisms of equivariant objects from `X`
to `Y` form a `k`-submodule of the morphisms of `C` between the underlying objects, so the
multiple of a morphism of equivariant objects by a scalar `a` of `k` is its multiple by `a` in
`C`. It is the `k`-linear structure for which the forgetful functor to `C` is `k`-linear.

See more: standard textbooks -/
instance linear : Linear k (Equivariant T) where
  homModule X Y := (homSubmodule k X Y).module
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

end Linear

end Equivariant

end TensorCat
