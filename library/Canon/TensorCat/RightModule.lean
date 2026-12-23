import Canon.TensorCat.LocalModule

/-!
# Right modules over an algebra in a monoidal category

For an algebra (monoid object) `A` in a monoidal category `C`, a right `A`-module is an object
with a unital and associative action of `A` from the right.  This file defines the category
`TensorCat.RightMod A` of right `A`-modules (the category written `C_A`), with the additive and
linear structure inherited from `C`, and, when `C` is braided, the class of local modules among
them.

## Main definitions

* `TensorCat.RightMod A`: right `A`-modules; a category, preadditive and `k`-linear when `C` is
  so and its tensor product is additive, respectively `k`-linear, in each variable.
* `TensorCat.RightMod.forget A`: the underlying object.
* `TensorCat.RightMod.free A X`: the free module `X ⊗ A`.
* `TensorCat.RightMod.isLocal A`: the class of local (dyslectic) modules.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right module over a monoid object `A` of a monoidal category `C`: an object `X` with an
action `act : X ⊗ A ⟶ X` for which the unit of `A` acts as the identity and acting by a product
is acting twice.  These are the objects of the category `C_A`.

Convention: stated for an algebra object of any monoidal category; the sources take a multitensor or braided fusion category.

See more: egno-tensor-categories p.159
See more: lan-kong-wen-modular-extensions p.9 -/
structure RightMod (A : C) [MonObj A] where
  /-- The underlying object. -/
  X : C
  /-- The right action of `A`. -/
  act : X ⊗ A ⟶ X
  /-- The unit of `A` acts as the identity. -/
  act_one : X ◁ η[A] ≫ act = (ρ_ X).hom
  /-- Acting by a product is acting twice. -/
  act_mul : X ◁ μ[A] ≫ act = (α_ X A A).inv ≫ act ▷ A ≫ act

namespace RightMod

variable {A : C} [MonObj A]

/-- The identity commutes with the actions. -/
theorem id_intertwine (M : RightMod A) : M.act ≫ 𝟙 M.X = 𝟙 M.X ▷ A ≫ M.act := by
  simp

/-- A composite of morphisms that commute with the actions commutes with them. -/
theorem comp_intertwine {M N K : RightMod A} {f : M.X ⟶ N.X} {g : N.X ⟶ K.X}
    (hf : M.act ≫ f = f ▷ A ≫ N.act) (hg : N.act ≫ g = g ▷ A ≫ K.act) :
    M.act ≫ f ≫ g = (f ≫ g) ▷ A ≫ K.act := by
  rw [← Category.assoc, hf, Category.assoc, hg]
  simp

/-- A morphism of right modules is a morphism of the underlying objects that commutes with the
actions. -/
def Hom (M N : RightMod A) : Type v :=
  { f : M.X ⟶ N.X // M.act ≫ f = f ▷ A ≫ N.act }

instance category : Category (RightMod A) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.X, id_intertwine M⟩
  comp f g := ⟨f.1 ≫ g.1, comp_intertwine f.2 g.2⟩

/-- The forgetful functor from right modules to the ambient category. -/
def forget (A : C) [MonObj A] : RightMod A ⥤ C where
  obj M := M.X
  map f := f.1

instance forget_faithful : (forget A).Faithful where
  map_injective h := Subtype.ext h

/-- The underlying morphism of a composite of morphisms of right modules. -/
theorem comp_val {M N K : RightMod A} (f : M ⟶ N) (g : N ⟶ K) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- The underlying morphism of an identity of right modules. -/
theorem id_val (M : RightMod A) : (𝟙 M : M ⟶ M).1 = 𝟙 M.X :=
  rfl

/-- Morphisms of right modules with the same underlying morphism are equal. -/
@[ext]
theorem hom_ext {M N : RightMod A} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The zero morphism commutes with the actions. -/
theorem zero_intertwine (M N : RightMod A) :
    M.act ≫ (0 : M.X ⟶ N.X) = (0 : M.X ⟶ N.X) ▷ A ≫ N.act :=
  LocalMod.intertwine_zero M.act N.act

/-- A sum of morphisms that commute with the actions commutes with them. -/
theorem add_intertwine {M N : RightMod A} {f g : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act)
    (hg : M.act ≫ g = g ▷ A ≫ N.act) : M.act ≫ (f + g) = (f + g) ▷ A ≫ N.act :=
  LocalMod.intertwine_add hf hg

/-- The negative of a morphism that commutes with the actions commutes with them. -/
theorem neg_intertwine {M N : RightMod A} {f : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    M.act ≫ (-f) = (-f) ▷ A ≫ N.act :=
  LocalMod.intertwine_neg hf

/-- A scalar multiple of a morphism that commutes with the actions commutes with them. -/
theorem smul_intertwine {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {M N : RightMod A} (r : k) {f : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    M.act ≫ (r • f) = (r • f) ▷ A ≫ N.act :=
  LocalMod.intertwine_smul r hf

/-- The morphisms of `C` between the underlying objects of two right modules that commute with
the actions, as an additive subgroup of all morphisms. -/
def homAddSubgroup (M N : RightMod A) : AddSubgroup (M.X ⟶ N.X) where
  carrier := { f | M.act ≫ f = f ▷ A ≫ N.act }
  zero_mem' := zero_intertwine M N
  add_mem' := add_intertwine
  neg_mem' := neg_intertwine

/-- Right modules over an algebra of a preadditive monoidal category whose tensor product is
additive in each variable form a preadditive category: zero, sums and negatives of module maps
are those of the underlying morphisms. -/
instance preadditive : Preadditive (RightMod A) where
  homGroup M N := inferInstanceAs (AddCommGroup (homAddSubgroup M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance forget_additive : (forget A).Additive where
  map_add := rfl

/-- The underlying morphism of a sum of morphisms of right modules. -/
theorem add_val {M N : RightMod A} (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 :=
  rfl

/-- The underlying morphism of the zero morphism of right modules. -/
theorem zero_val (M N : RightMod A) : (0 : M ⟶ N).1 = 0 :=
  rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Right modules over an algebra of a `k`-linear monoidal category whose tensor product is
`k`-linear in each variable form a `k`-linear category, the category `C_A`: zero, sums and
negatives of module maps (`preadditive`) and their scalar multiples are those of the underlying
morphisms, so the forgetful functor is linear.

Convention: `k` is any semiring and `C` any linear monoidal category; the source takes a fusion category over a field.

See more: dmno-witt-group-non p.8 -/
instance linear : Linear k (RightMod A) where
  homModule M N :=
    letI : SMul k (M ⟶ N) := ⟨fun r f => ⟨r • f.1, smul_intertwine r f.2⟩⟩
    Function.Injective.module k (forget A).mapAddHom (fun _ _ h => Subtype.ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

instance forget_linear : (forget A).Linear k where
  map_smul _ _ := rfl

/-- The underlying morphism of a scalar multiple of a morphism of right modules. -/
theorem smul_val {M N : RightMod A} (r : k) (f : M ⟶ N) : (r • f).1 = r • f.1 :=
  rfl

end Preadditive

/-- The free right module on an object `X`: the object `X ⊗ A`, with `A` acting by
multiplication on the second factor. -/
def free (A : C) [MonObj A] (X : C) : RightMod A where
  X := X ⊗ A
  act := (α_ X A A).hom ≫ X ◁ μ[A]
  act_one := LocalMod.free_act_one A X
  act_mul := LocalMod.free_act_mul A X

variable [BraidedCategory C]

variable (A) in
/-- The local (dyslectic) right modules: those whose action is unchanged when preceded by the
double braiding `X ⊗ A ⟶ A ⊗ X ⟶ X ⊗ A`.  The category of local modules is
`TensorCat.LocalMod A`.

See more: lan-kong-wen-modular-extensions p.9
See more: kirillov-ostrik-ade p.8 -/
def isLocal : ObjectProperty (RightMod A) := fun M =>
  (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act

end RightMod

end TensorCat
