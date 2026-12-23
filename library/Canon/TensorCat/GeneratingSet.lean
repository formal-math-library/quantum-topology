/-
Generating sets of morphisms of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Generating sets of a monoidal category

A set `S` of morphisms of a monoidal category generates the category when every morphism can
be built from the morphisms of `S` by composition and tensor product, identity morphisms being
available without being listed.  The morphisms that can be built from `S` are those lying in
every class of morphisms that contains `S` and the identities and is closed under composition
and tensor product; so `S` is generating when each such class consists of all morphisms.

Sets and classes of morphisms are Mathlib's `MorphismProperty C`, and
`TensorCat.IsGeneratingSet S` says that `S` is a generating set.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A set `S` of morphisms of a monoidal category `C` is a generating set for `C` when every
morphism of `C` can be built from morphisms of `S` by repeated composition and tensor
product, identity morphisms being available without being members of `S`: every class `W`
of morphisms that contains `S` and the identity morphisms and is closed under composition
and under tensor products of morphisms contains every morphism of `C`.

Convention: only the identity morphisms are given for free. In a monoidal category that is not strict the associativity and unit isomorphisms must be built from `S` as well; in a strict one they are identities.

See more: kock-frobenius-algebras-2d-tqft-notes p.13
See more: kock-frobenius-algebras-2d-tqft-notes p.14
See more: kock-frobenius-algebras-2d-tqft-notes p.13 -/
def IsGeneratingSet {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (S : MorphismProperty C) : Prop :=
  ∀ W : MorphismProperty C, (∀ ⦃X Y : C⦄ (f : X ⟶ Y), S f → W f) → (∀ X : C, W (𝟙 X)) →
    (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) →
    (∀ ⦃X₁ Y₁ X₂ Y₂ : C⦄ (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g)) →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f

end TensorCat
