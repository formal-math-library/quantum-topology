/-
Formal deformations of the constraints of a monoidal category (Crane–Yetter, Davydov).
-/
import Canon.TensorCat.FormalExt

/-!
# Formal deformations of a tensor category

A preadditive monoidal category `C` has a formal extension `TensorCat.FormalExt C`: the same
objects, with formal power series `∑ fₙ xⁿ` of morphisms of `C` as morphisms.  A formal
deformation of `C` keeps the objects and their tensor product, tensors a series with an object
coefficientwise, and replaces the associativity and unit constraints by isomorphisms of the
formal extension that reduce to the original ones modulo `x`.

## Main definitions

* `TensorCat.FormalDeformation`: a formal (power series) deformation of the constraints.
* `TensorCat.FormalDeformation.trivial`: the undeformed constraints.
* `TensorCat.FormalDeformation.IsEquivalent`: equivalence of deformations (a monoidal structure
  on the identity functor that reduces to the identity modulo `x`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

open FormalExt

/-- A formal (power series) deformation of a preadditive monoidal category `C`.  The formal
extension of `C` keeps its tensor product of objects, and a series is tensored with an object
coefficientwise; the associator and the two unitors are replaced by isomorphisms of the formal
extension whose constant terms are the constraints of `C`, which are natural and satisfy the
pentagon and triangle identities.

See more: crane-yetter-deformations-tensor-categories p.2
Convention: naturality is asked against constant series only (this gives it for all series). -/
structure FormalDeformation (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] where
  /-- The deformed associator. -/
  assoc (X Y Z : C) : of ((X ⊗ Y) ⊗ Z) ≅ of (X ⊗ (Y ⊗ Z))
  assoc_zero : ∀ X Y Z : C, (assoc X Y Z).hom 0 = (α_ X Y Z).hom := by intros; rfl
  assoc_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
    const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (assoc Y₁ Y₂ Y₃).hom =
      (assoc X₁ X₂ X₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  /-- The deformed left unitor. -/
  leftUnitor (X : C) : of (𝟙_ C ⊗ X) ≅ of X
  leftUnitor_zero : ∀ X : C, (leftUnitor X).hom 0 = (λ_ X).hom := by intros; rfl
  leftUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    const (𝟙_ C ◁ f) ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ const f
  /-- The deformed right unitor. -/
  rightUnitor (X : C) : of (X ⊗ 𝟙_ C) ≅ of X
  rightUnitor_zero : ∀ X : C, (rightUnitor X).hom 0 = (ρ_ X).hom := by intros; rfl
  rightUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    const (f ▷ 𝟙_ C) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ const f
  pentagon : ∀ W X Y Z : C,
    whiskerRight (assoc W X Y).hom Z ≫ (assoc W (X ⊗ Y) Z).hom ≫ whiskerLeft W (assoc X Y Z).hom =
      (assoc (W ⊗ X) Y Z).hom ≫ (assoc W X (Y ⊗ Z)).hom
  triangle : ∀ X Y : C,
    (assoc X (𝟙_ C) Y).hom ≫ whiskerLeft X (leftUnitor Y).hom =
      whiskerRight (rightUnitor X).hom Y

namespace FormalDeformation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The trivial deformation: the constraints of `C` themselves, as constant series.

See more: standard textbooks -/
def trivial (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : FormalDeformation C where
  assoc X Y Z := constIso (α_ X Y Z)
  leftUnitor X := constIso (λ_ X)
  rightUnitor X := constIso (ρ_ X)
  assoc_naturality f₁ f₂ f₃ := by
    simp only [constIso, ← const_comp, associator_naturality]
  leftUnitor_naturality f := by
    simp only [constIso, ← const_comp, MonoidalCategory.leftUnitor_naturality]
  rightUnitor_naturality f := by
    simp only [constIso, ← const_comp, MonoidalCategory.rightUnitor_naturality]
  pentagon W X Y Z := by
    simp only [constIso, whiskerLeft_const, whiskerRight_const, ← const_comp,
      MonoidalCategory.pentagon]
  triangle X Y := by
    simp only [constIso, whiskerLeft_const, whiskerRight_const, ← const_comp,
      MonoidalCategory.triangle]

/-- Two formal deformations `D`, `D'` of `C` are equivalent when the identity functor of the
formal extension carries a monoidal structure from `D` to `D'`: there are isomorphisms
`μ X Y` of `X ⊗ Y` and `ε` of the unit in the formal extension, with identities as constant
terms, natural in `X` and `Y`, and compatible with the associators and unitors of `D`
(source) and `D'` (target).

See more: crane-yetter-deformations-tensor-categories p.2 -/
def IsEquivalent (D D' : FormalDeformation C) : Prop :=
  ∃ (μ : ∀ X Y : C, of (X ⊗ Y) ≅ of (X ⊗ Y)) (ε : of (𝟙_ C) ≅ of (𝟙_ C)),
    (∀ X Y : C, (μ X Y).hom 0 = 𝟙 (X ⊗ Y)) ∧ ε.hom 0 = 𝟙 (𝟙_ C) ∧
    (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (f ⊗ₘ g) ≫ (μ Y₁ Y₂).hom = (μ X₁ X₂).hom ≫ const (f ⊗ₘ g)) ∧
    (∀ X Y Z : C,
      whiskerRight (μ X Y).hom Z ≫ (μ (X ⊗ Y) Z).hom ≫ (D.assoc X Y Z).hom =
        (D'.assoc X Y Z).hom ≫ whiskerLeft X (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom) ∧
    (∀ X : C, (D'.leftUnitor X).hom =
      whiskerRight ε.hom X ≫ (μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom) ∧
    (∀ X : C, (D'.rightUnitor X).hom =
      whiskerLeft X ε.hom ≫ (μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom)

end FormalDeformation

end TensorCat
