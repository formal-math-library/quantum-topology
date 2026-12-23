import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The category of square-zero extensions

An object of the square-zero extension of a category is a pair of objects, thought of as its parts
of degree zero and of degree one, and a morphism is a pair of morphisms. A separate type keeps the
tensor product in which two parts of degree one multiply to zero apart from the componentwise
one of a product of categories.

## Main definitions

* `BraidedDualizability.BrTensModel.Duals.SquareZero`: the pairs.
* `SquareZero.degZero`, `SquareZero.degOne`: the two parts as functors.
* `SquareZero.inZero`, `SquareZero.inOne`: the pairs concentrated in one degree.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel.Duals

universe v v' u u' w

/-- A pair of objects: the parts of degree zero and of degree one. -/
structure SquareZero (C : Type u) where
  /-- The part of degree zero. -/
  zero' : C
  /-- The part of degree one. -/
  one' : C

namespace SquareZero

variable {C : Type u} [Category.{v} C]

/-- A pair of morphisms. -/
@[ext]
structure Hom (x y : SquareZero C) where
  /-- In degree zero. -/
  zero' : x.zero' ⟶ y.zero'
  /-- In degree one. -/
  one' : x.one' ⟶ y.one'

/-- Pairs of morphisms form a category. -/
@[simps]
instance category : Category.{v} (SquareZero C) where
  Hom x y := Hom x y
  id x := ⟨𝟙 x.zero', 𝟙 x.one'⟩
  comp f g := ⟨f.zero' ≫ g.zero', f.one' ≫ g.one'⟩

/-- Morphisms of pairs are equal when both parts are. -/
@[ext]
theorem hom_ext {x y : SquareZero C} {f g : x ⟶ y} (h₀ : f.zero' = g.zero')
    (h₁ : f.one' = g.one') : f = g :=
  Hom.ext h₀ h₁

/-- An isomorphism of pairs from isomorphisms in both degrees. -/
@[simps]
def isoMk {x y : SquareZero C} (e₀ : x.zero' ≅ y.zero') (e₁ : x.one' ≅ y.one') : x ≅ y where
  hom := ⟨e₀.hom, e₁.hom⟩
  inv := ⟨e₀.inv, e₁.inv⟩

variable (C)

/-- The part of degree zero. -/
@[simps]
def degZero : SquareZero C ⥤ C where
  obj x := x.zero'
  map f := f.zero'

/-- The part of degree one. -/
@[simps]
def degOne : SquareZero C ⥤ C where
  obj x := x.one'
  map f := f.one'

variable {C}

section Preadditive

variable [Preadditive C]

instance {x y : SquareZero C} : Zero (x ⟶ y) := ⟨⟨0, 0⟩⟩

instance {x y : SquareZero C} : Add (x ⟶ y) :=
  ⟨fun f g ↦ ⟨f.zero' + g.zero', f.one' + g.one'⟩⟩

instance {x y : SquareZero C} : Neg (x ⟶ y) := ⟨fun f ↦ ⟨-f.zero', -f.one'⟩⟩

@[simp] theorem zero_zero' {x y : SquareZero C} : (0 : x ⟶ y).zero' = 0 := rfl

@[simp] theorem zero_one' {x y : SquareZero C} : (0 : x ⟶ y).one' = 0 := rfl

@[simp] theorem add_zero' {x y : SquareZero C} (f g : x ⟶ y) :
    (f + g).zero' = f.zero' + g.zero' := rfl

@[simp] theorem add_one' {x y : SquareZero C} (f g : x ⟶ y) :
    (f + g).one' = f.one' + g.one' := rfl

@[simp] theorem neg_zero' {x y : SquareZero C} (f : x ⟶ y) : (-f).zero' = -f.zero' := rfl

@[simp] theorem neg_one' {x y : SquareZero C} (f : x ⟶ y) : (-f).one' = -f.one' := rfl

/-- Pairs are preadditive degree by degree. -/
instance preadditive : Preadditive (SquareZero C) where
  homGroup x y :=
    { add_assoc := fun _ _ _ ↦ by ext <;> simp [add_assoc]
      zero_add := fun _ ↦ by ext <;> simp
      add_zero := fun _ ↦ by ext <;> simp
      neg_add_cancel := fun _ ↦ by ext <;> simp
      add_comm := fun _ _ ↦ by ext <;> simp [add_comm]
      nsmul := nsmulRec
      zsmul := zsmulRec }

instance : (degZero C).Additive where
  map_add := rfl

instance : (degOne C).Additive where
  map_add := rfl

variable {R : Type w} [Semiring R] [Linear R C]

instance {x y : SquareZero C} : SMul R (x ⟶ y) := ⟨fun r f ↦ ⟨r • f.zero', r • f.one'⟩⟩

@[simp] theorem smul_zero' {x y : SquareZero C} (r : R) (f : x ⟶ y) :
    (r • f).zero' = r • f.zero' := rfl

@[simp] theorem smul_one' {x y : SquareZero C} (r : R) (f : x ⟶ y) :
    (r • f).one' = r • f.one' := rfl

/-- Pairs are linear degree by degree. -/
instance linear : Linear R (SquareZero C) where
  homModule x y :=
    { one_smul := fun _ ↦ by ext <;> simp
      mul_smul := fun _ _ _ ↦ by ext <;> simp [mul_smul]
      smul_zero := fun _ ↦ by ext <;> simp
      smul_add := fun _ _ _ ↦ by ext <;> simp
      add_smul := fun _ _ _ ↦ by ext <;> simp [add_smul]
      zero_smul := fun _ ↦ by ext <;> simp }
  smul_comp _ _ _ _ _ _ := by ext <;> simp
  comp_smul _ _ _ _ _ _ := by ext <;> simp

instance : (degZero C).Linear R where
  map_smul _ _ := rfl

instance : (degOne C).Linear R where
  map_smul _ _ := rfl

variable [HasZeroObject C]

open ZeroObject

variable (C)

/-- The pairs concentrated in degree zero. -/
@[simps]
def inZero : C ⥤ SquareZero C where
  obj a := ⟨a, 0⟩
  map f := ⟨f, 𝟙 0⟩

/-- The pairs concentrated in degree one. -/
@[simps]
def inOne : C ⥤ SquareZero C where
  obj m := ⟨0, m⟩
  map f := ⟨𝟙 0, f⟩

variable {C}

instance : (inOne C).Full where
  map_surjective f := ⟨f.one', SquareZero.hom_ext ((isZero_zero C).eq_of_src _ _) rfl⟩

instance : (inOne C).Faithful where
  map_injective h := congrArg Hom.one' h

/-- A pair whose part of degree zero vanishes is concentrated in degree one. -/
def isoInOne {z : SquareZero C} (h : IsZero z.zero') : z ≅ (inOne C).obj z.one' :=
  isoMk (h.iso (isZero_zero C)) (Iso.refl _)

end Preadditive

end SquareZero

end BraidedDualizability.BrTensModel.Duals

end
