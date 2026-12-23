/-
Moving an object past the coend of `b ⊗ b*`.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Moving an object past the coend of `b ⊗ b*`

In a monoidal category with left duals, let `L` be an object with morphisms `i_b : b ⊗ b* ⟶ L`, for
example the coend `∫^b b ⊗ b*`. An object `x` on the left of `b ⊗ b*` joins `b`, and comes out on
the right of `L`.

## Main definition

* `Published3.dualCoendSlide i x b`: the morphism `x ⊗ (b ⊗ b*) ⟶ L ⊗ x`.
-/

namespace Published3

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The morphism `x ⊗ (b ⊗ b*) ⟶ L ⊗ x` that gives the half-braiding `λ_x : x ⊗ L ⟶ L ⊗ x` of the
coend `L = ∫^b b ⊗ b*` on its component `i_b : b ⊗ b* ⟶ L`. The coevaluation of `x` creates `x* ⊗ x`
on the right, `b* ⊗ x*` is taken for the dual of `x ⊗ b`, and `i_{x ⊗ b}` is applied: `x ⊗ b ⊗ b* ⟶
(x ⊗ b) ⊗ (b* ⊗ x*) ⊗ x ≅ (x ⊗ b) ⊗ (x ⊗ b)* ⊗ x ⟶ L ⊗ x`.

Convention: the dual `b*` with the evaluation `b ⊗ b* ⟶ 𝟙` is Mathlib's left dual.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.26 -/
def dualCoendSlide {L : C} (i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L) (x b : C) :
    x ⊗ (b ⊗ (ᘁb : C)) ⟶ L ⊗ x :=
  (α_ x b (ᘁb : C)).inv ≫ (ρ_ _).inv ≫ ((x ⊗ b) ⊗ (ᘁb : C)) ◁ η_ (ᘁx : C) x ≫
    (α_ _ (ᘁx : C) x).inv ≫ ((α_ (x ⊗ b) (ᘁb : C) (ᘁx : C)).hom ≫
      (x ⊗ b) ◁ (leftDualTensorIso x b).inv ≫ i (x ⊗ b)) ▷ x

end Published3
