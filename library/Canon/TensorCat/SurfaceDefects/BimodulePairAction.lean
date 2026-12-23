/-
The actions of two algebras on a product of two bimodules over them in a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Two bimodules over a pair of algebras

Let `A` and `B` be algebras of a braided category and `X`, `Y` two `A`–`B`-bimodules.  On `X ⊗ Y`
the algebra `A` acts from the left through `X`, and through `Y` after passing over `X` by the
braiding; `B` acts from the right through `Y`, and through `X` after passing under `Y`.

* `DefectTQFT.pairLeftFst`, `DefectTQFT.pairLeftSnd`, `DefectTQFT.pairRightFst`,
  `DefectTQFT.pairRightSnd`: these actions.
* `DefectTQFT.IsBalancedOverPair X Y h`: after `h` the two actions of either algebra agree.
* `DefectTQFT.pairUnit`, `DefectTQFT.pairUnitElement`: `A ⊗ B` and the product of the two units.
* `DefectTQFT.pairUnitAct`, `DefectTQFT.actPairUnit`: how `A ⊗ B` acts on a bimodule from either
  side.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] (X Y : Bimod (Mon.mk A) (Mon.mk B))

/-- `A` acts on `X ⊗ Y` through `X`. -/
def pairLeftFst : A ⊗ (X.X ⊗ Y.X) ⟶ X.X ⊗ Y.X :=
  (α_ A X.X Y.X).inv ≫ X.actLeft ▷ Y.X

/-- `A` passes over `X` by the braiding and acts on `Y`. -/
def pairLeftSnd : A ⊗ (X.X ⊗ Y.X) ⟶ X.X ⊗ Y.X :=
  (α_ A X.X Y.X).inv ≫ (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ Y.actLeft

/-- `B` passes under `Y` and acts on `X`. -/
def pairRightFst : (X.X ⊗ Y.X) ⊗ B ⟶ X.X ⊗ Y.X :=
  (α_ X.X Y.X B).hom ≫ X.X ◁ (β_ Y.X B).hom ≫ (α_ X.X B Y.X).inv ≫ X.actRight ▷ Y.X

/-- `B` acts on `X ⊗ Y` through `Y`. -/
def pairRightSnd : (X.X ⊗ Y.X) ⊗ B ⟶ X.X ⊗ Y.X :=
  (α_ X.X Y.X B).hom ≫ X.X ◁ Y.actRight

/-- A morphism `h` out of `X ⊗ Y` is **balanced over `(A, B)`**: acting by `A` on `X` agrees
with moving `A` over `X` and acting on `Y`, and acting by `B` on `Y` agrees with moving `B` under
`Y` and acting on `X`. -/
def IsBalancedOverPair {Z : E} (h : X.X ⊗ Y.X ⟶ Z) : Prop :=
  pairLeftFst X Y ≫ h = pairLeftSnd X Y ≫ h ∧ pairRightFst X Y ≫ h = pairRightSnd X Y ≫ h

variable (A B) in
/-- The unit `A ⊗ B`, acted on by multiplication from outside. -/
abbrev pairUnit : Bimod (Mon.mk A) (Mon.mk B) where
  X := A ⊗ B
  actLeft := (α_ A A B).inv ≫ μ[A] ▷ B
  actRight := (α_ A B B).hom ≫ A ◁ μ[B]
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    have h : B ◁ μ[B] ≫ μ[B] = (α_ B B B).inv ≫ μ[B] ▷ B ≫ μ[B] := by
      rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, h]
    monoidal
  middle_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange,
      associator_inv_naturality_right_assoc]
    monoidal

variable (A B) in
/-- The product of the two units, which generates `A ⊗ B`. -/
def pairUnitElement : 𝟙_ E ⟶ A ⊗ B :=
  (λ_ (𝟙_ E)).inv ≫ (η[A] ⊗ₘ η[B])

/-- `(a ⊗ b) ⊗ x ↦ a · (x · b)`, `b` passing under `x`. -/
def pairUnitAct : (A ⊗ B) ⊗ X.X ⟶ X.X :=
  (α_ A B X.X).hom ≫ A ◁ ((β_ X.X B).inv ≫ X.actRight) ≫ X.actLeft

/-- `x ⊗ (a ⊗ b) ↦ (a · x) · b`, `a` passing back over `x`. -/
def actPairUnit : X.X ⊗ (A ⊗ B) ⟶ X.X :=
  (α_ X.X A B).inv ≫ ((β_ A X.X).inv ≫ X.actLeft) ▷ B ≫ X.actRight

end DefectTQFT
