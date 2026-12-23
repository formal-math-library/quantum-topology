/-
The distinguished invertible object of a finite tensor category.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple

/-!
# The distinguished invertible object

In a finite tensor category the projective cover of the unit object has a simple socle, an
invertible object: the distinguished invertible object. The socle is the least subobject that
contains every simple subobject.

## Main definitions

* `TensorCat.IsDistinguishedInvertible D`: `D` is the socle of a projective cover of the unit.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- An object `D` is the *distinguished invertible object* of `C` when it is the socle of a
projective cover `P` of the unit object, the least subobject of `P` that contains every simple
subobject: there is a monomorphism `D ⟶ P` through which every monomorphism from a simple object
to `P` factors, and it factors through every other monomorphism to `P` with that property.

See more: eno-analogue-radford-s p.11
See more: dsps-dualizable-tensor-categories p.77
Convention: sources differ on the name: this is ENO's `D̃ ≅ D`, whose injective hull is `P`, not its dual, EGNO's `X_ρ`. That it is simple and invertible in a finite tensor category is a theorem, no clause. Any monoidal category with zero morphisms is allowed; without such a cover none qualifies. -/
def IsDistinguishedInvertible (D : C) : Prop :=
  ∃ (P : C) (p : P ⟶ 𝟙_ C), IsUniversalProjectiveCover p ∧
    ∃ i : D ⟶ P, Mono i ∧
      (∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D, f ≫ i = j) ∧
      ∀ (D' : C) (i' : D' ⟶ P), Mono i' →
        (∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D', f ≫ i' = j) →
        ∃ f : D ⟶ D', f ≫ i' = i

end TensorCat
