/-
Invertible objects of a monoidal category and pointed categories.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Invertible objects and pointed categories

An object of a monoidal category is invertible when it has a dual for which evaluation and
coevaluation are isomorphisms; a category is pointed when each of its simple objects is
invertible.

Duals are Mathlib's: an exact pairing of `X` with `Y` has a coevaluation
`η_ X Y : 𝟙_ C ⟶ X ⊗ Y` and an evaluation `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` subject to the two zigzag
identities, and `Y` is then a right dual of `X`.

## Main definitions

* `TensorCat.IsInvertible X`: the object `X` is invertible.
* `TensorCat.IsPointed C`: every simple object of `C` is invertible.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- An object `X` of a monoidal category is invertible when it has a right dual `Y`, given by
an exact pairing of `X` with `Y`, whose evaluation `Y ⊗ X ⟶ 𝟙_ C` and coevaluation
`𝟙_ C ⟶ X ⊗ Y` are both isomorphisms.

Convention: the dual is Mathlib's right dual (evaluation on `Y ⊗ X`, coevaluation into `X ⊗ Y`); it is required to exist for `X` alone, so the category need not be rigid.

See more: egno-tensor-categories p.60 -/
def IsInvertible {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) : Prop :=
  ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y)

/-- A monoidal category with zero morphisms is pointed when each of its simple objects is
invertible.

Convention: stated for every monoidal category with zero morphisms; the source asks for a tensor category, which is the case in which the notion is used.

See more: egno-tensor-categories p.125 -/
def IsPointed (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [CategoryTheory.Limits.HasZeroMorphisms C] : Prop :=
  ∀ X : C, Simple X → IsInvertible X

end TensorCat
