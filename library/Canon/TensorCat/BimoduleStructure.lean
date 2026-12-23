/-
Bimodule categories as structures: two actions and a middle associativity constraint subject
to two pentagons.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Bimodule category structures

A `(C, D)`-bimodule category is a category `M` with a left `C`-module category structure, a
right `D`-module category structure and a natural family of isomorphisms
`b_{X,M,Z} : (X ⊗ M) ⊗ Z ≅ X ⊗ (M ⊗ Z)`, the middle associativity constraints, subject to two
pentagon conditions, one for each action.

`TensorCat.BimoduleStructure C D M` is the type of these data on a category `M`.  The module
category structures are Mathlib's `MonoidalLeftAction C M` and `MonoidalRightAction D M`.

The class `TensorCat.BimoduleCategory C D M` has the two actions as parameters and asks in
addition for the two triangles with the unit isomorphisms of the actions.  These follow from
the pentagons, and the tests identify the two notions.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂

/-- A `(C, D)`-bimodule category structure on a category `M`, for monoidal categories `C` and
`D`: a left action of `C` on `M`, a right action of `D` on `M`, and isomorphisms
`b_{X,m,Z} : (X ⊙ₗ m) ⊙ᵣ Z ≅ X ⊙ₗ (m ⊙ᵣ Z)`, natural in the three variables, such that
* the two morphisms from `((X ⊗ Y) ⊙ₗ m) ⊙ᵣ Z` to `X ⊙ₗ (Y ⊙ₗ (m ⊙ᵣ Z))` built from `b` and
  the associator of the left action agree,
* the two morphisms from `(X ⊙ₗ m) ⊙ᵣ (W ⊗ Z)` to `X ⊙ₗ ((m ⊙ᵣ W) ⊙ᵣ Z)` built from `b` and
  the associator of the right action agree.

Convention: a left or right module category structure is Mathlib's `MonoidalLeftAction` or `MonoidalRightAction`: action on objects and morphisms, associator, unit isomorphism and their coherence laws.

See more: egno-tensor-categories p.150
See more: egno-tensor-categories p.150 -/
structure BimoduleStructure (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D] (M : Type u₂) [Category.{v₂} M] where
  /-- The left `C`-module category structure of `M`. -/
  [leftAction : MonoidalLeftAction C M]
  /-- The right `D`-module category structure of `M`. -/
  [rightAction : MonoidalRightAction D M]
  /-- The middle associativity constraint `b_{X,m,Z} : (X ⊙ₗ m) ⊙ᵣ Z ≅ X ⊙ₗ (m ⊙ᵣ Z)`. -/
  middle (X : C) (m : M) (Z : D) : (X ⊙ₗ m) ⊙ᵣ Z ≅ X ⊙ₗ (m ⊙ᵣ Z)
  /-- The middle associativity constraint is natural in the three variables. -/
  middle_hom_naturality {X X' : C} {m m' : M} {Z Z' : D} (f : X ⟶ X') (g : m ⟶ m')
      (h : Z ⟶ Z') :
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (middle X' m' Z').hom = (middle X m Z).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h))
  /-- The pentagon of the middle constraint with the associator of the left action. -/
  pentagon_left (X Y : C) (m : M) (Z : D) :
      ((αₗ X Y m).hom ⊵ᵣ Z) ≫ (middle X (Y ⊙ₗ m) Z).hom ≫ (X ⊴ₗ (middle Y m Z).hom) =
        (middle (X ⊗ Y) m Z).hom ≫ (αₗ X Y (m ⊙ᵣ Z)).hom
  /-- The pentagon of the middle constraint with the associator of the right action. -/
  pentagon_right (X : C) (m : M) (W Z : D) :
      (middle X m (W ⊗ Z)).hom ≫ (X ⊴ₗ (αᵣ m W Z).hom) =
        (αᵣ (X ⊙ₗ m) W Z).hom ≫ ((middle X m W).hom ⊵ᵣ Z) ≫ (middle X (m ⊙ᵣ W) Z).hom

end TensorCat
