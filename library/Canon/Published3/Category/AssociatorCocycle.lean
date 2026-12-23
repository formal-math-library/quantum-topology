/-
First order deformations of the associativity isomorphisms of a tensor category.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Deforming the associator to first order

Let `C` be a monoidal category whose morphisms can be added, with associativity isomorphisms
`α_{X,Y,Z} : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`.  A first order deformation replaces `α` by `α + ε a`, where
`ε² = 0` and `a` is a natural transformation between the same functors.  The pentagon identity for
`α + ε a` is a linear condition on `a`, and two choices of `a` give equivalent deformations when
they differ by the coboundary of a natural endomorphism of the tensor product.

## Main definitions

* `Published3.AssociatorDeformation.IsCocycle a`: the pentagon identity for `α + ε a`.
* `Published3.AssociatorDeformation.coboundary φ`: the change of `a` made by `1 + ε φ`.
-/

namespace Published3.AssociatorDeformation

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` of a natural transformation `a` between
the two ways of forming the tensor product of three objects. -/
abbrev component (a : leftAssocTensor C ⟶ rightAssocTensor C) (X Y Z : C) :
    (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) :=
  a.app (X, Y, Z)

/-- The component `φ_{X,Y} : X ⊗ Y ⟶ X ⊗ Y` of a natural endomorphism `φ` of the tensor product. -/
abbrev tensorComponent (φ : tensor C ⟶ tensor C) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  φ.app (X, Y)

variable [Preadditive C]

/-- A natural transformation `a` with components `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` is a
**cocycle** when `α + ε a` satisfies the pentagon identity for `ε² = 0`.  In each of the two sides
of the pentagon one associativity isomorphism `α` at a time is replaced by `a`; the sum of the three
composites on the one side equals the sum of the two composites on the other.

See more: crane-yetter-deformations-tensor-categories p.4
Convention: wider than the source, `C` is any preadditive monoidal category, not an abelian one over a field. -/
def IsCocycle (a : leftAssocTensor C ⟶ rightAssocTensor C) : Prop :=
  ∀ W X Y Z : C,
    component a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
          (α_ W X Y).hom ▷ Z ≫ component a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ component a X Y Z =
      component a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom +
        (α_ (W ⊗ X) Y Z).hom ≫ component a W X (Y ⊗ Z)

/-- The **coboundary** `δ φ` of a natural endomorphism `φ` of the tensor product, with components
`φ_{X,Y} : X ⊗ Y ⟶ X ⊗ Y`.  At `X, Y, Z` it is the alternating sum
`X ⊗ φ_{Y,Z} - φ_{X⊗Y,Z} + φ_{X,Y⊗Z} - φ_{X,Y} ⊗ Z`, in which each term is composed with the
associativity isomorphism so that it goes from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)`.

See more: crane-yetter-deformations-tensor-categories p.4
Convention: the last term has the sign that the equation `b = a + δ φ` of the page needs, which the general formula for `δ` one page earlier leaves out.  Wider than the source as for `IsCocycle`. -/
def coboundary [MonoidalPreadditive C] (φ : tensor C ⟶ tensor C) :
    leftAssocTensor C ⟶ rightAssocTensor C where
  app := fun (X, Y, Z) =>
    (α_ X Y Z).hom ≫ X ◁ tensorComponent φ Y Z - tensorComponent φ (X ⊗ Y) Z ≫ (α_ X Y Z).hom +
      (α_ X Y Z).hom ≫ tensorComponent φ X (Y ⊗ Z) - tensorComponent φ X Y ▷ Z ≫ (α_ X Y Z).hom
  naturality := by
    rintro ⟨X, Y, Z⟩ ⟨X', Y', Z'⟩ ⟨f, g, h⟩
    have hφ {A B A' B' : C} (s : A ⟶ A') (t : B ⟶ B') :
        (s ⊗ₘ t) ≫ tensorComponent φ A' B' = tensorComponent φ A B ≫ (s ⊗ₘ t) :=
      φ.naturality (X := (A, B)) (Y := (A', B')) (s, t)
    change ((f ⊗ₘ g) ⊗ₘ h) ≫ _ = _ ≫ (f ⊗ₘ (g ⊗ₘ h))
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
      Preadditive.sub_comp, Category.assoc]
    rw [associator_naturality_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft, hφ,
      hφ f, reassoc_of% hφ (f ⊗ₘ g) h, associator_naturality, tensorHom_comp_whiskerRight_assoc, hφ,
      whiskerLeft_comp_tensorHom, ← associator_naturality, whiskerRight_comp_tensorHom_assoc]

end Published3.AssociatorDeformation
