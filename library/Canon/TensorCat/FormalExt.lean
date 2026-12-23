/-
The formal extension of a preadditive category: morphisms are formal power series.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Canon.Lemmas.TensorCat.CauchyProduct

/-!
# The formal extension of a preadditive category

For a preadditive category `C` its formal extension `TensorCat.FormalExt C` has the same
objects, and formal power series `∑ fₙ xⁿ` of morphisms of `C` as morphisms, composed by the
Cauchy product.  When `C` is monoidal, series are tensored with objects coefficientwise.

These are the supporting constructions for formal deformations of monoidal categories, see
`TensorCat.FormalDeformation`.

* `TensorCat.FormalExt`: the formal extension, with its category structure.
* `TensorCat.FormalExt.const`: a morphism of `C` as a constant series.
* `TensorCat.FormalExt.whiskerLeft`, `TensorCat.FormalExt.whiskerRight`: coefficientwise
  tensor product of a series with an object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- The formal extension of a preadditive category `C`: the same objects, with formal power
series `∑ fₙ xⁿ` of morphisms of `C` as morphisms (see `FormalExt.category`). -/
def FormalExt (C : Type u) : Type u := C

namespace FormalExt

variable {C : Type u}

/-- An object of `C`, seen in the formal extension. -/
abbrev of (X : C) : FormalExt C := X

/-- The underlying object of `C`. -/
abbrev as (X : FormalExt C) : C := X

section Category

variable [Category.{v} C] [Preadditive C]

/-- Morphisms of the formal extension are sequences `n ↦ fₙ` of morphisms of `C`, read as
`∑ fₙ xⁿ`; the identity is the constant series and composition is the Cauchy product
`(f ≫ g)ₙ = ∑_{i + j = n} fᵢ ≫ gⱼ`. -/
instance category : Category.{v} (FormalExt C) where
  Hom X Y := ℕ → (X.as ⟶ Y.as)
  id X := fun n => if n = 0 then 𝟙 X.as else 0
  comp f g := fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2
  id_comp f := Cauchy.id_comp f
  comp_id f := Cauchy.comp_id f
  assoc f g h := Cauchy.assoc f g h

/-- A morphism of `C` as a constant power series. -/
def const {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y := fun n => if n = 0 then f else 0

/-- Constant series compose as in `C`. -/
theorem const_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    const (f ≫ g) = const f ≫ const g :=
  funext fun n => (Cauchy.const_comp_const f g n).symm

/-- An isomorphism of `C` as an isomorphism of the formal extension, by constant series. -/
def constIso {X Y : C} (e : X ≅ Y) : of X ≅ of Y where
  hom := const e.hom
  inv := const e.inv
  hom_inv_id := by rw [← const_comp, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← const_comp, e.inv_hom_id]; rfl

end Category

section Monoidal

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Tensoring a power series of morphisms on the left with an object, coefficientwise. -/
def whiskerLeft (X : C) {Y Z : C} (f : of Y ⟶ of Z) : of (X ⊗ Y) ⟶ of (X ⊗ Z) :=
  fun n => X ◁ f n

/-- Tensoring a power series of morphisms on the right with an object, coefficientwise. -/
def whiskerRight {X Y : C} (f : of X ⟶ of Y) (Z : C) : of (X ⊗ Z) ⟶ of (Y ⊗ Z) :=
  fun n => f n ▷ Z

variable [MonoidalPreadditive C]

/-- Whiskering a constant series on the left. -/
theorem whiskerLeft_const (X : C) {Y Z : C} (f : Y ⟶ Z) :
    whiskerLeft X (const f) = const (X ◁ f) := by
  funext n
  by_cases h : n = 0 <;> simp [whiskerLeft, const, h]

/-- Whiskering a constant series on the right. -/
theorem whiskerRight_const {X Y : C} (f : X ⟶ Y) (Z : C) :
    whiskerRight (const f) Z = const (f ▷ Z) := by
  funext n
  by_cases h : n = 0 <;> simp [whiskerRight, const, h]

end Monoidal

end FormalExt

end TensorCat
