import Canon.Lemmas.TensorCat.LocalModule.FreeAction
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Local modules over an algebra in a braided monoidal category

For an algebra (monoid object) `A` in a braided monoidal category `C`, a right `A`-module `M`
is *local* (or dyslectic) when the double braiding of `M` with `A` does not change the action.
This file defines the type `TensorCat.LocalMod A` of local right `A`-modules, its category
structure (module maps) with the additive and linear structure inherited from `C`, the
forgetful functor to `C`, and the free module `X ⊗ A` on an object `X` that centralizes `A`.

## Main definitions

* `TensorCat.LocalMod A`: local right `A`-modules; a category, preadditive and `k`-linear when
  `C` is so and its tensor product is additive, respectively `k`-linear, in each variable.
* `TensorCat.LocalMod.forget A`: the underlying object.
* `TensorCat.LocalMod.isoMk`: isomorphisms of local modules from isomorphisms in `C`.
* `TensorCat.LocalMod.free A X h`: the free local module `X ⊗ A`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A local right module over a monoid object `A` of a braided monoidal category `C`: an object
`X` with an action `act : X ⊗ A ⟶ X` that is unital and associative, and such that the double
braiding `X ⊗ A ⟶ A ⊗ X ⟶ X ⊗ A` followed by the action is the action.

See more: lan-kong-wen-modular-extensions p.9
See more: lan-kong-wen-modular-extensions p.8 -/
structure LocalMod (A : C) [MonObj A] where
  /-- The underlying object. -/
  X : C
  /-- The right action of `A`. -/
  act : X ⊗ A ⟶ X
  /-- The unit of `A` acts as the identity. -/
  act_one : X ◁ η[A] ≫ act = (ρ_ X).hom
  /-- Acting by a product is acting twice. -/
  act_mul : X ◁ μ[A] ≫ act = (α_ X A A).inv ≫ act ▷ A ≫ act
  /-- Locality: the double braiding with `A` does not change the action. -/
  act_local : (β_ X A).hom ≫ (β_ A X).hom ≫ act = act

namespace LocalMod

variable {A : C} [MonObj A]

/-- A morphism of local modules is a morphism of the underlying objects that commutes with
the actions. -/
def Hom (M N : LocalMod A) : Type v :=
  { f : M.X ⟶ N.X // M.act ≫ f = f ▷ A ≫ N.act }

instance category : Category (LocalMod A) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.X, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [← Category.assoc, f.2, Category.assoc, g.2]; simp⟩

/-- The forgetful functor from local modules to the ambient category. -/
def forget (A : C) [MonObj A] : LocalMod A ⥤ C where
  obj M := M.X
  map f := f.1

/-- An isomorphism of local modules from an isomorphism of the underlying objects that commutes
with the actions. -/
def isoMk {M N : LocalMod A} (e : M.X ≅ N.X) (h : M.act ≫ e.hom = e.hom ▷ A ≫ N.act) :
    M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The morphisms of `C` between the underlying objects of two local modules that commute with
the actions, as an additive subgroup of all morphisms. -/
def homAddSubgroup (M N : LocalMod A) : AddSubgroup (M.X ⟶ N.X) where
  carrier := { f | M.act ≫ f = f ▷ A ≫ N.act }
  zero_mem' := intertwine_zero M.act N.act
  add_mem' := intertwine_add
  neg_mem' := intertwine_neg

/-- Local modules over an algebra of a preadditive braided monoidal category whose tensor
product is additive in each variable form a preadditive category: zero, sums and negatives of
module maps are those of the underlying morphisms. -/
instance preadditive : Preadditive (LocalMod A) where
  homGroup M N := inferInstanceAs (AddCommGroup (homAddSubgroup M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance forget_additive : (forget A).Additive where
  map_add := rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Local modules over an algebra of a `k`-linear braided monoidal category whose tensor
product is `k`-linear in each variable form a `k`-linear category: a scalar multiple of a module
map is the scalar multiple of the underlying morphism. -/
instance linear : Linear k (LocalMod A) where
  homModule M N :=
    letI : SMul k (M ⟶ N) := ⟨fun r f => ⟨r • f.1, intertwine_smul r f.2⟩⟩
    Function.Injective.module k (forget A).mapAddHom (fun _ _ h => Subtype.ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

instance forget_linear : (forget A).Linear k where
  map_smul _ _ := rfl

end Preadditive

/-- The free local module on an object `X` that centralizes a commutative algebra `A`: the
object `X ⊗ A`, on which `A` acts by multiplication on the second factor,
`(X ⊗ A) ⊗ A ⟶ X ⊗ (A ⊗ A) ⟶ X ⊗ A`.  The action is local because the double braiding of `X`
with `A` is the identity and `A` is commutative.

See more: egno-tensor-categories p.229
See more: lan-kong-wen-modular-extensions p.9 -/
def free (A : C) [MonObj A] [IsCommMonObj A] (X : C) (h : Centralize X A) : LocalMod A where
  X := X ⊗ A
  act := (α_ X A A).hom ≫ X ◁ μ[A]
  act_one := free_act_one A X
  act_mul := free_act_mul A X
  act_local := free_act_local A X h

end LocalMod

end TensorCat
