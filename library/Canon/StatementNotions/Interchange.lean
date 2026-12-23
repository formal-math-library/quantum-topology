/-
The interchange of two composites along a square in a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Interchange along a square

Composition of pairs in two variables, such as composition side by side in a tricategory, treats
one variable first and then the other. Two such composites are interchanged along a square.

## Main definitions

* `StatementNotions.interchange`: the interchange of two composites along a square.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two composites `p ≫ q` and `r ≫ s` with a square from `q ≫ r` to `t ≫ u` between them: they
compose to the composite of `p ≫ t` and `u ≫ s`. -/
def interchange {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂} {r : x₂ ⟶ y₂}
    {s : y₂ ⟶ z} {v : x₂ ⟶ z} {t : x₁ ⟶ y₁} {u : y₁ ⟶ y₂} (c : w ≅ p ≫ q) (d : v ≅ r ≫ s)
    (S : q ≫ r ≅ t ≫ u) : w ≫ v ≅ (p ≫ t) ≫ u ≫ s :=
  whiskerRightIso c v ≪≫ whiskerLeftIso (p ≫ q) d ≪≫ α_ p q (r ≫ s) ≪≫
    whiskerLeftIso p ((α_ q r s).symm ≪≫ whiskerRightIso S s ≪≫ α_ t u s) ≪≫ (α_ p t (u ≫ s)).symm

end StatementNotions
