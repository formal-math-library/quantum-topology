import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Drinfeld centre of a monoidal category, with its linear structure

Mathlib's `CategoryTheory.Center C` is the category of objects of `C` with a half-braiding;
it is monoidal and braided.  This file gives it a name of the library, `TensorCat.DrinfeldCenter C`,
on which further structure can be declared, and adds what the centre inherits from a
preadditive or linear monoidal category `C`: sums and scalar multiples of morphisms.

* `TensorCat.DrinfeldCenter C`: the centre, with Mathlib's category, tensor product and braiding.
* `TensorCat.DrinfeldCenter.forget`: the functor to `C` that forgets the half-braiding.
* `TensorCat.DrinfeldCenter.halfBraiding`, `mk`, `homMk`: the half-braiding of an object, and
  objects and morphisms from their data.
* `TensorCat.DrinfeldCenter.instPreadditive`, `TensorCat.DrinfeldCenter.instLinear`: the centre
  as a preadditive category and, for every semiring of scalars of `C`, as a linear category
  (Mathlib's classes): zero, sums, negatives and scalar multiples of morphisms of the centre
  are those of the underlying morphisms (`forget_map_zero`, `forget_map_add`,
  `forget_map_smul`). They are the only structures for which the forgetful functor is additive,
  respectively linear (`existsUnique_preadditive`, `existsUnique_linear`), and the tensor
  product of the centre is additive and linear in each variable.
* `TensorCat.DrinfeldCenter.IsInherited`: an additive and a linear structure on the centre are
  inherited from `C` when sums and scalar multiples of morphisms of the centre lie over those
  of the underlying morphisms; the structure of the centre is inherited (`isInherited`) and is
  the only inherited one (`IsInherited.preadditive_eq`, `IsInherited.linear_eq`).
* `TensorCat.center_add_f`, `center_smul_f`, ...: the same facts for the underlying morphism
  `f.f` of a morphism of Mathlib's `Center C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

namespace DrinfeldCenter

/-- The Drinfeld centre with all its structure: Mathlib's type `Center C` of objects of `C`
with a half-braiding, its category structure, its tensor product and its braiding. -/
@[reducible]
def bundle (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × BraidedCategory Z :=
  ⟨Center C, inferInstance, inferInstance, inferInstance⟩

end DrinfeldCenter

/-- The Drinfeld centre `Z(C)` of a monoidal category `C`, a braided monoidal category.  Its
objects are pairs of an object `X` of `C` and a half-braiding: isomorphisms `X ⊗ U ≅ U ⊗ X`,
natural in `U`, whose value at `U ⊗ U'` is the composite of the values at `U` and at `U'`.
Its morphisms are the morphisms of `C` that commute with the half-braidings.  The tensor
product of two objects is the tensor product of the underlying objects with the composite
half-braiding, the unit is the unit of `C` with the half-braiding given by the unitors, and
the braiding of `X` and `Y` is the half-braiding of `X` at the underlying object of `Y`.

This is Mathlib's `CategoryTheory.Center C` with its category structure, its tensor product
and its braiding, under a name of its own, so that structures which Mathlib does not put on
the centre can be declared on it: `DrinfeldCenter C` is the type of objects of the package
`DrinfeldCenter.bundle C`, and the three instances declared after it are the other three
components of that package.

Convention: the central object is the left factor of the source of its half-braiding, X ⊗ U ≅ U ⊗ X, as in Mathlib and in Müger's Definition 3.1; the half-braiding U ⊗ Z ≅ Z ⊗ U of Etingof, Gelaki, Nikshych and Ostrik is the inverse.

See more: muger-subfactors-categories-ii p.9
See more: egno-tensor-categories p.179 -/
def DrinfeldCenter (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type max u v :=
  (DrinfeldCenter.bundle C).1

namespace DrinfeldCenter

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance instCategory : Category (DrinfeldCenter C) :=
  (bundle C).2.1

instance instMonoidalCategory : MonoidalCategory (DrinfeldCenter C) :=
  (bundle C).2.2.1

instance instBraidedCategory : BraidedCategory (DrinfeldCenter C) :=
  (bundle C).2.2.2

/-- The forgetful functor from the Drinfeld centre to `C` with its monoidal structure:
Mathlib's `Center.forget C`, which sends an object with a half-braiding to the object and a
morphism to itself, and Mathlib's monoidal structure on it, whose structure morphisms are
identities. -/
@[reducible]
def forgetBundle (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (F : DrinfeldCenter C ⥤ C) × F.Monoidal :=
  ⟨Center.forget C, (inferInstance : (Center.forget C).Monoidal)⟩

variable (C) in
/-- The forgetful functor from the Drinfeld centre to `C`, a monoidal functor: it sends an
object with a half-braiding to the object, and a morphism to itself, and the tensor product
and the unit of the centre to those of `C`.  It is Mathlib's `Center.forget`, the functor of
the package `DrinfeldCenter.forgetBundle C`; its monoidal structure is the instance declared
after it, the other component of that package.

See more: muger-subfactors-categories-ii p.49
See more: kirillov-balsam-turaev-viro-extended-tqft p.6
Convention: the functor is Müger's `H : Z₁(C) → C`, `(X, e_X) ↦ X`; the structure morphisms of its monoidal structure are identities. -/
def forget : DrinfeldCenter C ⥤ C :=
  (forgetBundle C).1

instance instMonoidalForget : (forget C).Monoidal :=
  (forgetBundle C).2

instance : (forget C).Faithful where
  map_injective h := Center.Hom.ext h

instance : (forget C).ReflectsIsomorphisms :=
  inferInstanceAs (Center.forget C).ReflectsIsomorphisms

/-- The half-braiding of an object `X` of the Drinfeld centre at an object `U` of `C`: the
isomorphism `X ⊗ U ≅ U ⊗ X` that is part of `X`, written on the underlying object of `X`.

See more: muger-subfactors-categories-ii p.8
Convention: the family is natural in `U`, satisfies the braid relation and consists of isomorphisms, these being the laws of the objects of the centre; the unit property (iv) of Definition 3.1 then holds as well, since it follows from (ii) and (iii) (the source's Lemma 3.2). -/
def halfBraiding (X : DrinfeldCenter C) (U : C) :
    (forget C).obj X ⊗ U ≅ U ⊗ (forget C).obj X :=
  (show Center C from X).2.β U

/-- The object of the Drinfeld centre given by an object of `C` and a half-braiding on it. -/
def mk (X : C) (b : HalfBraiding X) : DrinfeldCenter C :=
  (⟨X, b⟩ : Center C)

/-- The morphism of the Drinfeld centre given by a morphism of `C` between the underlying
objects that commutes with the half-braidings. -/
def homMk {X Y : DrinfeldCenter C} (f : (forget C).obj X ⟶ (forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f) :
    X ⟶ Y :=
  (⟨f, comm⟩ : Center.Hom (show Center C from X) (show Center C from Y))

@[simp]
theorem forget_obj_mk (X : C) (b : HalfBraiding X) : (forget C).obj (mk X b) = X :=
  rfl

@[simp]
theorem halfBraiding_mk (X : C) (b : HalfBraiding X) (U : C) :
    halfBraiding (mk X b) U = b.β U :=
  rfl

@[simp]
theorem forget_map_homMk {X Y : DrinfeldCenter C} (f : (forget C).obj X ⟶ (forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f) :
    (forget C).map (homMk f comm) = f :=
  rfl

/-- Two morphisms of the Drinfeld centre with the same underlying morphism of `C` are equal. -/
theorem hom_ext {X Y : DrinfeldCenter C} {f g : X ⟶ Y}
    (h : (forget C).map f = (forget C).map g) : f = g :=
  (forget C).map_injective h

/-- A morphism of the Drinfeld centre commutes with the half-braidings. -/
@[reassoc]
theorem halfBraiding_comm {X Y : DrinfeldCenter C} (f : X ⟶ Y) (U : C) :
    (forget C).map f ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ (forget C).map f :=
  Center.Hom.comm f U

/-- The half-braiding is natural in its second argument. -/
@[reassoc]
theorem halfBraiding_naturality (X : DrinfeldCenter C) {U U' : C} (f : U ⟶ U') :
    (forget C).obj X ◁ f ≫ (halfBraiding X U').hom =
      (halfBraiding X U).hom ≫ f ▷ (forget C).obj X :=
  HalfBraiding.naturality (Sigma.snd (show Center C from X)) f

/-- The half-braiding at a tensor product is the composite of the half-braidings at the
factors. -/
theorem halfBraiding_tensor (X : DrinfeldCenter C) (U U' : C) :
    (halfBraiding X (U ⊗ U')).hom =
      (α_ _ _ _).inv ≫ (halfBraiding X U).hom ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ (halfBraiding X U').hom ≫ (α_ _ _ _).inv :=
  HalfBraiding.monoidal (Sigma.snd (show Center C from X)) U U'

/-- The underlying object of a tensor product in the Drinfeld centre is the tensor product of
the underlying objects. -/
@[simp]
theorem forget_obj_tensor (X Y : DrinfeldCenter C) :
    (forget C).obj (X ⊗ Y) = (forget C).obj X ⊗ (forget C).obj Y :=
  rfl

/-- The underlying object of the unit of the Drinfeld centre is the unit of `C`. -/
@[simp]
theorem forget_obj_unit : (forget C).obj (𝟙_ (DrinfeldCenter C)) = 𝟙_ C :=
  rfl

/-- The half-braiding of a tensor product in the Drinfeld centre: first the second factor is
moved across, then the first. -/
theorem halfBraiding_tensorObj (X Y : DrinfeldCenter C) (U : C) :
    (halfBraiding (X ⊗ Y) U).hom =
      (α_ _ _ _).hom ≫ (forget C).obj X ◁ (halfBraiding Y U).hom ≫ (α_ _ _ _).inv ≫
        (halfBraiding X U).hom ▷ (forget C).obj Y ≫ (α_ _ _ _).hom :=
  rfl

/-- The half-braiding of the unit of the Drinfeld centre is the unit constraint
`𝟙_ C ⊗ U ≅ U ≅ U ⊗ 𝟙_ C`. -/
theorem halfBraiding_unit (U : C) :
    halfBraiding (𝟙_ (DrinfeldCenter C)) U = λ_ U ≪≫ (ρ_ U).symm :=
  rfl

/-- The braiding of the Drinfeld centre is the half-braiding of its first argument at the
underlying object of the second. -/
@[simp]
theorem forget_map_braiding_hom (X Y : DrinfeldCenter C) :
    (forget C).map (β_ X Y).hom = (halfBraiding X ((forget C).obj Y)).hom :=
  rfl

end Monoidal

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The zero morphism of `C` commutes with the half-braidings of two objects of the centre. -/
theorem zero_central (X Y : DrinfeldCenter C) (U : C) :
    (0 : (forget C).obj X ⟶ (forget C).obj Y) ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ 0 := by
  simp

/-- The sum of the morphisms underlying two morphisms of the centre commutes with the
half-braidings. -/
theorem add_central {X Y : DrinfeldCenter C} (f g : X ⟶ Y) (U : C) :
    ((forget C).map f + (forget C).map g) ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ ((forget C).map f + (forget C).map g) := by
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, halfBraiding_comm,
    halfBraiding_comm, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]

/-- The negative of the morphism underlying a morphism of the centre commutes with the
half-braidings. -/
theorem neg_central {X Y : DrinfeldCenter C} (f : X ⟶ Y) (U : C) :
    (-(forget C).map f) ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ (-(forget C).map f) := by
  have h₁ := ((tensoringRight C).obj U).map_neg (f := (forget C).map f)
  have h₂ := ((tensoringLeft C).obj U).map_neg (f := (forget C).map f)
  dsimp at h₁ h₂
  rw [h₁, h₂, Preadditive.neg_comp, Preadditive.comp_neg, halfBraiding_comm]

/-- A scalar multiple of the morphism underlying a morphism of the centre commutes with the
half-braidings. -/
theorem smul_central {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X Y : DrinfeldCenter C} (r : k) (f : X ⟶ Y) (U : C) :
    (r • (forget C).map f) ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ (r • (forget C).map f) := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, halfBraiding_comm,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The Drinfeld centre of a preadditive category with additive tensor product is preadditive:
morphisms of the centre are added as morphisms of `C`. -/
instance instPreadditive : Preadditive (DrinfeldCenter C) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨homMk 0 (zero_central X Y)⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => homMk (_ + _) (add_central f g)⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => homMk (-_) (neg_central f)⟩
    { add_assoc := fun _ _ _ => hom_ext (add_assoc _ _ _)
      zero_add := fun _ => hom_ext (zero_add _)
      add_zero := fun _ => hom_ext (add_zero _)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun _ => hom_ext (neg_add_cancel _)
      add_comm := fun _ _ => hom_ext (add_comm _ _) }
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add ..)

/-- The Drinfeld centre of a linear category with bilinear tensor product is linear (Müger,
Lemma 3.5): the multiple of a morphism of the centre is its multiple as a morphism of `C`. -/
instance instLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    Linear k (DrinfeldCenter C) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) :=
      ⟨fun r f => homMk (r • (forget C).map f) (smul_central r f)⟩
    { one_smul := fun _ => hom_ext (one_smul _ _)
      mul_smul := fun _ _ _ => hom_ext (mul_smul _ _ _)
      smul_zero := fun _ => hom_ext (smul_zero _)
      smul_add := fun _ _ _ => hom_ext (smul_add _ _ _)
      add_smul := fun _ _ _ => hom_ext (add_smul _ _ _)
      zero_smul := fun _ => hom_ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul ..)

/-- The forgetful functor from the Drinfeld centre is additive. -/
@[instance]
theorem forget_additive : (forget C).Additive :=
  ⟨rfl⟩

/-- The forgetful functor from the Drinfeld centre is linear. -/
@[instance]
theorem forget_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (forget C).Linear k :=
  ⟨fun _ _ => rfl⟩

/-- A sum of morphisms of the Drinfeld centre has the sum of the underlying morphisms as its
underlying morphism. -/
theorem forget_map_add {X Y : DrinfeldCenter C} (f g : X ⟶ Y) :
    (forget C).map (f + g) = (forget C).map f + (forget C).map g :=
  rfl

/-- The zero morphism of the Drinfeld centre has underlying morphism zero. -/
theorem forget_map_zero (X Y : DrinfeldCenter C) :
    (forget C).map (0 : X ⟶ Y) = 0 :=
  rfl

/-- A scalar multiple of a morphism of the Drinfeld centre has the scalar multiple of the
underlying morphism as its underlying morphism. -/
theorem forget_map_smul (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X Y : DrinfeldCenter C} (r : k) (f : X ⟶ Y) :
    (forget C).map (r • f) = r • (forget C).map f :=
  rfl

/-- The additive structure of the Drinfeld centre is the only one for which the forgetful
functor is additive. -/
theorem existsUnique_preadditive :
    ∃! P : Preadditive (DrinfeldCenter C),
      @Functor.Additive (DrinfeldCenter C) C _ _ P _ (forget C) := by
  refine ⟨instPreadditive, inferInstance, ?_⟩
  intro P hP
  have key : ∀ X Y : DrinfeldCenter C, P.homGroup X Y = instPreadditive.homGroup X Y := by
    intro X Y
    refine AddCommGroup.ext ?_
    funext f g
    exact hom_ext (@Functor.map_add _ _ _ _ P _ (forget C) hP X Y f g)
  cases P with
  | mk hg ac ca =>
    have : hg = instPreadditive.homGroup := funext fun X => funext fun Y => key X Y
    subst this
    rfl

/-- The `k`-linear structure of the Drinfeld centre is the only one for which the forgetful
functor is `k`-linear. -/
theorem existsUnique_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    ∃! L : Linear k (DrinfeldCenter C),
      @Functor.Linear k _ (DrinfeldCenter C) C _ _ _ _ L _ (forget C) := by
  refine ⟨instLinear k, inferInstance, ?_⟩
  intro L hL
  have key : ∀ X Y : DrinfeldCenter C, L.homModule X Y = (instLinear k).homModule X Y := by
    intro X Y
    refine Module.ext' _ _ ?_
    intro r f
    exact hom_ext (@Functor.Linear.map_smul k _ _ _ _ _ _ _ L _ (forget C) hL X Y f r)
  cases L with
  | mk hm sc cs =>
    have : hm = (instLinear k).homModule := funext fun X => funext fun Y => key X Y
    subst this
    rfl

/-- The tensor product of the Drinfeld centre is additive in each variable. -/
@[instance]
theorem monoidalPreadditiveB : MonoidalPreadditive (DrinfeldCenter C) :=
  monoidalPreadditive_of_faithful (forget C)

/-- The tensor product of the Drinfeld centre is linear in each variable. -/
@[instance]
theorem monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (DrinfeldCenter C) :=
  MonoidalLinear.ofFaithful k (forget C)

end Linear

section Inherited

/-- An additive structure and a `k`-linear structure on the Drinfeld centre of a `k`-linear
monoidal category `C` are *inherited from `C`* when morphisms of the centre are added and
multiplied by scalars as morphisms of `C`:

* the sum of two morphisms of the centre lies over the sum of the underlying morphisms;
* the multiple of a morphism of the centre by a scalar lies over the multiple of the
  underlying morphism by that scalar.

This is the linear structure of Müger's Lemma 3.5 (if `C` is `F`-linear then so is `Z₁(C)`):
when the tensor product of `C` is bilinear there is exactly one inherited pair of structures
(`isInherited`, `IsInherited.preadditive_eq`, `IsInherited.linear_eq`), `instPreadditive` and
`instLinear`.

See more: muger-subfactors-categories-ii p.10
Convention: the `F`-linear structure that the source gives the centre is singled out by this property, sums and scalar multiples of morphisms of the centre being those of `C`: exactly one pair of structures has it. The scalars may form any semiring, where the source has a field. -/
def IsInherited (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Preadditive (DrinfeldCenter C)]
    [Linear k (DrinfeldCenter C)] : Prop :=
  (∀ {X Y : DrinfeldCenter C} (f g : X ⟶ Y),
    (forget C).map (f + g) = (forget C).map f + (forget C).map g) ∧
  ∀ {X Y : DrinfeldCenter C} (r : k) (f : X ⟶ Y),
    (forget C).map (r • f) = r • (forget C).map f

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The additive structure and the `k`-linear structure of the Drinfeld centre are inherited
from `C`. -/
theorem isInherited : IsInherited k C :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {k C}

omit [MonoidalLinear k C] in
/-- An inherited additive structure of the Drinfeld centre is its additive structure. -/
theorem IsInherited.preadditive_eq {P : Preadditive (DrinfeldCenter C)}
    {L : @Linear k _ (DrinfeldCenter C) _ P} (h : @IsInherited k _ C _ _ _ _ P L) :
    P = instPreadditive :=
  existsUnique_preadditive.unique (y₁ := P) (y₂ := instPreadditive)
    ⟨fun {_ _ f g} => h.1 f g⟩ inferInstance

/-- An inherited linear structure over the additive structure of the Drinfeld centre is its
linear structure. -/
theorem IsInherited.linear_eq {L : Linear k (DrinfeldCenter C)}
    (h : @IsInherited k _ C _ _ _ _ instPreadditive L) : L = instLinear k :=
  (existsUnique_linear k).unique (y₁ := L) (y₂ := instLinear k)
    ⟨fun f r => h.2 r f⟩ inferInstance

end Inherited

end DrinfeldCenter

section Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The preadditive structure of the Drinfeld centre, on Mathlib's `Center C`: for lemma files
that work with `Center C` directly, as a local instance. -/
@[instance_reducible]
def centerPreadditive : Preadditive (Center C) :=
  DrinfeldCenter.instPreadditive (C := C)

/-- The linear structure of the Drinfeld centre, on Mathlib's `Center C`: for lemma files that
work with `Center C` directly, as a local instance next to `TensorCat.centerPreadditive`. -/
@[instance_reducible]
def centerLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    @Linear k _ (Center C) _ centerPreadditive :=
  DrinfeldCenter.instLinear (C := C) k

section

attribute [local instance] centerPreadditive centerLinear

/-- The zero morphism of Mathlib's `Center C` has underlying morphism zero. -/
theorem center_zero_f (X Y : Center C) : (0 : X ⟶ Y).f = 0 :=
  DrinfeldCenter.forget_map_zero (C := C) X Y

/-- A sum of two morphisms of Mathlib's `Center C` has the sum of the underlying morphisms as
its underlying morphism. -/
theorem center_add_f {X Y : Center C} (f g : X ⟶ Y) : (f + g).f = f.f + g.f :=
  DrinfeldCenter.forget_map_add (C := C) f g

/-- A finite sum of morphisms of Mathlib's `Center C` has the sum of the underlying morphisms
as its underlying morphism. -/
theorem center_sum_f {X Y : Center C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).f = ∑ i ∈ s, (f i).f :=
  (DrinfeldCenter.forget C).map_sum (X := X) (Y := Y) f s

/-- A scalar multiple of a morphism of Mathlib's `Center C` has the scalar multiple of the
underlying morphism as its underlying morphism. -/
theorem center_smul_f (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X Y : Center C} (r : k) (f : X ⟶ Y) : (r • f).f = r • f.f :=
  DrinfeldCenter.forget_map_smul (C := C) k r f

end

end Center

end TensorCat
