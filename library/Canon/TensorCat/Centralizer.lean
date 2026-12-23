import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

/-!
# Centralizers and the Müger centre of a braided monoidal category

Two objects of a braided monoidal category centralize each other when their double braiding
is an identity morphism.  The objects centralizing a given class of objects form its
centralizer; the centralizer of the class of all objects is the Müger centre, whose objects
are also called transparent, central or degenerate.

Classes of objects are Mathlib's `ObjectProperty C`, so that a centralizer `P` has the full
subcategory `P.FullSubcategory` as its category.

## Main definitions

* `TensorCat.Centralize X Y`: the double braiding of `X` and `Y` is the identity.
* `TensorCat.centralizer P`: the objects centralizing every object of the class `P`.
* `TensorCat.mugerCenter C`: the objects centralizing every object of `C`.
* `TensorCat.HasTrivialMugerCenter C`: the only transparent objects are the finite direct
  sums of copies of the unit object.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two objects `X` and `Y` of a braided monoidal category centralize each other when the
double braiding `c_{Y,X} ∘ c_{X,Y}`, an endomorphism of `X ⊗ Y`, is the identity.

See more: egno-tensor-categories p.256 -/
def Centralize (X Y : C) : Prop :=
  (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- The centralizer of a class `P` of objects of a braided monoidal category: the class of
all objects `X` such that `X` and `Y` centralize each other for every object `Y` of `P`.
For a subcategory `D` this is the class of objects of the subcategory written `D'`.

See more: muger-structure-modular-categories p.6
See more: egno-tensor-categories p.256 -/
def centralizer (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ Y : C, P Y → Centralize X Y

variable (C) in
/-- The Müger centre of a braided monoidal category `C`, as a class of objects: the
centralizer of the class of all objects.  Its objects, the transparent objects, are those
whose double braiding with every object is an identity.

See more: muger-structure-modular-categories p.6 -/
def mugerCenter : ObjectProperty C :=
  centralizer ⊤

variable (C) in
/-- A braided monoidal category with zero morphisms has trivial Müger centre when each
transparent object is a direct sum of finitely many copies of the unit object: some
bicone on a finite constant family with value `𝟙_ C` is a biproduct and has a point
isomorphic to the object.

Convention: the number of copies may be zero, so a transparent zero object is allowed.

See more: muger-structure-modular-categories p.6 -/
def HasTrivialMugerCenter [HasZeroMorphisms C] : Prop :=
  ∀ X : C, mugerCenter C X →
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ C)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

end TensorCat
