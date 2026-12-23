import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The centre `Z(C)` of a monoidal category, by pairs `(Z, γ)`

The centre of a monoidal category `C` in the form of Etingof, Gelaki, Nikshych and Ostrik: an
object is an object `Z` of `C` with isomorphisms `γ X : X ⊗ Z ≅ Z ⊗ X`, natural in `X`, for
which the hexagon of `γ X`, `γ Y` and `γ (X ⊗ Y)` commutes; a morphism is a morphism of `C`
between the underlying objects that commutes with the isomorphisms `γ`.

* `TensorCat.ZCenter C`: the category of these pairs, the centre `Z(C)`.
* `TensorCat.ZCenter.obj`, `TensorCat.ZCenter.γ`, `TensorCat.ZCenter.hom`: the object and the
  isomorphisms of a pair, and the morphism of `C` under a morphism of the centre.
* `TensorCat.ZCenter.mk`, `TensorCat.ZCenter.homMk`: objects and morphisms from their data.

Mathlib's `CategoryTheory.Center C`, named `TensorCat.DrinfeldCenter C` in this library, has
the inverse isomorphisms `Z ⊗ X ≅ X ⊗ Z` as data; inverting `γ` is an isomorphism of categories
between the two, which keeps the underlying objects and morphisms.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- The centre `Z(C)` of a monoidal category `C`: a category, given with its objects, its
morphisms, its identities and its composition. Its objects are the pairs `(Z, γ)` of an object
`Z` of `C` and a natural isomorphism `γ` with components `γ X : X ⊗ Z ≅ Z ⊗ X` such that, for
all objects `X` and `Y`, the composite of `𝟙 X ⊗ γ Y`, the inverse associator
`X ⊗ (Z ⊗ Y) ≅ (X ⊗ Z) ⊗ Y`, `γ X ⊗ 𝟙 Y` and the associator `(Z ⊗ X) ⊗ Y ≅ Z ⊗ (X ⊗ Y)` is the
composite of the inverse associator `X ⊗ (Y ⊗ Z) ≅ (X ⊗ Y) ⊗ Z` and `γ (X ⊗ Y)`. Its morphisms
`(Z, γ) ⟶ (Z', γ')` are the morphisms `f : Z ⟶ Z'` of `C` with
`γ X ≫ (f ⊗ 𝟙 X) = (𝟙 X ⊗ f) ≫ γ' X` for every object `X`; they are composed as in `C`, and the
identity of `(Z, γ)` is the identity of `Z`.

See more: egno-tensor-categories p.179
See more: egno-tensor-categories p.179 -/
def ZCenter (C : Type u) [Category.{v} C] [MonoidalCategory C] : Cat.{v, max u v} :=
  @Cat.of
    (Σ Z : C, { γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X //
      (∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (γ Y).hom = (γ X).hom ≫ Z ◁ f) ∧
        ∀ X Y : C, X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom =
          (α_ X Y Z).inv ≫ (γ (X ⊗ Y)).hom })
    { Hom := fun A B =>
        { f : A.1 ⟶ B.1 // ∀ X : C, (A.2.1 X).hom ≫ f ▷ X = X ◁ f ≫ (B.2.1 X).hom }
      id := fun A => ⟨𝟙 A.1, fun X => by simp⟩
      comp := fun f g => ⟨f.1 ≫ g.1, fun X => by
        rw [comp_whiskerRight, ← Category.assoc, f.2, Category.assoc, g.2, ← Category.assoc]
        simp⟩
      id_comp := fun f => Subtype.ext (Category.id_comp f.1)
      comp_id := fun f => Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h => Subtype.ext (Category.assoc f.1 g.1 h.1) }

namespace ZCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object `Z` of an object `(Z, γ)` of the centre. -/
def obj (A : ZCenter C) : C :=
  A.1

/-- The isomorphism `γ X : X ⊗ Z ≅ Z ⊗ X` of an object `(Z, γ)` of the centre. -/
def γ (A : ZCenter C) (X : C) : X ⊗ obj A ≅ obj A ⊗ X :=
  A.2.1 X

/-- The morphism `Z ⟶ Z'` of `C` under a morphism `(Z, γ) ⟶ (Z', γ')` of the centre. -/
def hom {A B : ZCenter C} (f : A ⟶ B) : obj A ⟶ obj B :=
  f.1

/-- The object of the centre given by an object `Z` and isomorphisms `X ⊗ Z ≅ Z ⊗ X` that are
natural in `X` and satisfy the hexagon. -/
def mk (Z : C) (γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (γ Y).hom = (γ X).hom ≫ Z ◁ f)
    (hexagon : ∀ X Y : C, X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom =
      (α_ X Y Z).inv ≫ (γ (X ⊗ Y)).hom) : ZCenter C :=
  ⟨Z, γ, naturality, hexagon⟩

/-- The morphism of the centre given by a morphism of `C` between the objects of two objects
of the centre that commutes with their isomorphisms. -/
def homMk {A B : ZCenter C} (f : obj A ⟶ obj B)
    (comm : ∀ X : C, (γ A X).hom ≫ f ▷ X = X ◁ f ≫ (γ B X).hom) : A ⟶ B :=
  ⟨f, comm⟩

@[simp]
theorem obj_mk (Z : C) (γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (γ Y).hom = (γ X).hom ≫ Z ◁ f)
    (hexagon : ∀ X Y : C, X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom =
      (α_ X Y Z).inv ≫ (γ (X ⊗ Y)).hom) : obj (mk Z γ naturality hexagon) = Z :=
  rfl

@[simp]
theorem γ_mk (Z : C) (γ' : ∀ X : C, X ⊗ Z ≅ Z ⊗ X)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (γ' Y).hom = (γ' X).hom ≫ Z ◁ f)
    (hexagon : ∀ X Y : C, X ◁ (γ' Y).hom ≫ (α_ X Z Y).inv ≫ (γ' X).hom ▷ Y ≫ (α_ Z X Y).hom =
      (α_ X Y Z).inv ≫ (γ' (X ⊗ Y)).hom) (X : C) : γ (mk Z γ' naturality hexagon) X = γ' X :=
  rfl

@[simp]
theorem hom_homMk {A B : ZCenter C} (f : obj A ⟶ obj B)
    (comm : ∀ X : C, (γ A X).hom ≫ f ▷ X = X ◁ f ≫ (γ B X).hom) : hom (homMk f comm) = f :=
  rfl

@[simp]
theorem hom_id (A : ZCenter C) : hom (𝟙 A) = 𝟙 (obj A) :=
  rfl

@[simp]
theorem hom_comp {A B D : ZCenter C} (f : A ⟶ B) (g : B ⟶ D) : hom (f ≫ g) = hom f ≫ hom g :=
  rfl

end ZCenter

end TensorCat
