import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Simple bimodules

* `CategoryTheory.BimoduleStructure.IsSimple`: a bimodule without proper non-zero sub-bimodules.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

/-- An `(A, B)`-bimodule is simple when it is not zero and every non-zero monomorphism into it
from a bimodule, commuting with both actions, is an isomorphism: it has no sub-bimodules other
than zero and itself.

See more: standard textbooks
Convention: sub-bimodules are monomorphisms of the ambient category that commute with the actions. -/
def BimoduleStructure.IsSimple {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasZeroMorphisms C] {A B M : C} [MonObj A] [MonObj B] (P : BimoduleStructure A B M) : Prop :=
  ¬ IsZero M ∧ ∀ (N : C) (Q : BimoduleStructure A B N) (f : N ⟶ M),
    A ◁ f ≫ P.actLeft = Q.actLeft ≫ f → f ▷ B ≫ P.actRight = Q.actRight ≫ f →
      Mono f → f ≠ 0 → IsIso f

end CategoryTheory
