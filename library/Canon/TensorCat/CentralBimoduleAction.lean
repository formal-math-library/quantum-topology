/-
The two actions on the carrier of a monoidal bimodule.
-/
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.TensorCat.CentralBimodule
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The actions on a monoidal bimodule

A monoidal `A`–`B`-bimodule `P` with functor `φ` has the left action `φ (a, 𝟙) ⊗ x` of `A` and
the right action `x ⊗ φ (𝟙, b)` of `B` on its carrier. They are not global instances.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]

/-- The restriction `a ↦ φ (a, 𝟙)` of the functor of a monoidal bimodule to the first factor. -/
abbrev left (P : CentralBimodule.{w, v, u} k A B) : A ⥤ DrinfeldCenter P.carrier :=
  Prod.sectL A (𝟙_ B) ⋙ P.functor

/-- The restriction `b ↦ φ (𝟙, b)` of the functor of a monoidal bimodule to the second factor. -/
abbrev right (P : CentralBimodule.{w, v, u} k A B) : B ⥤ DrinfeldCenter P.carrier :=
  Prod.sectR (𝟙_ A) B ⋙ P.functor

/-- The left action `a ⊙ₗ x = φ (a, 𝟙) ⊗ x` of `A` on a monoidal `A`–`B`-bimodule. -/
@[instance_reducible]
def leftAction (P : CentralBimodule.{w, v, u} k A B) : MonoidalLeftAction A P.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((P.left ⋙ DrinfeldCenter.forget P.carrier) ⋙
      MonoidalLeftAction.curriedActionMop P.carrier P.carrier)

/-- The right action `x ⊙ᵣ b = x ⊗ φ (𝟙, b)` of `B` on a monoidal `A`–`B`-bimodule. -/
@[instance_reducible]
def rightAction (P : CentralBimodule.{w, v, u} k A B) : MonoidalRightAction B P.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((P.right ⋙ DrinfeldCenter.forget P.carrier) ⋙
      MonoidalRightAction.curriedAction P.carrier P.carrier)

end TensorCat.CentralBimodule
