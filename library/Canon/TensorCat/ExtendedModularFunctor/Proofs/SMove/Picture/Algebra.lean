/-
The morphisms of the levels of the picture of the S-move.
-/
import Canon.TensorCat.TensorWord

/-!
# The levels of the picture of the S-move

Between the two coupons the picture has three levels: a cup with the coupon `g` between the
strands `X` and `X'`, two crossings, and a cap with the coupon `f`.  Their composite is the loop
on the words between the two coupons.

## Main definitions

* `BordismPresentation.ModularFunctor.cupLevel`, `crossingLevel`, `capLevel`: the three
  morphisms.

## Main results

* `BordismPresentation.ModularFunctor.levels_eq_loopWord`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The lowest level: the cup of `Y` with the coupon `g` between the strands `X` and `X'`. -/
def cupLevel (V X X' : C) {Y Y' : C} (g : Yᘁ ⟶ Y') :
    V ⊗ X ⊗ X' ⊗ 𝟙_ C ⟶ V ⊗ X ⊗ (Y ⊗ Y') ⊗ X' :=
  V ◁ X ◁ ((ρ_ X').hom ≫ (λ_ X').inv ≫ (η_ Y Yᘁ ≫ Y ◁ g) ▷ X')

/-- The middle level: the strand `X` passes in front of `Y` and `Y'` in front of `X'`. -/
def crossingLevel (V X X' Y Y' : C) :
    V ⊗ X ⊗ (Y ⊗ Y') ⊗ X' ⟶ V ⊗ Y ⊗ (X ⊗ X') ⊗ Y' :=
  V ◁ (X ◁ (α_ Y Y' X').hom ≫ (α_ X Y (Y' ⊗ X')).inv ≫ ((β_ X Y).hom ⊗ₘ (β_ Y' X').hom) ≫
    (α_ Y X (X' ⊗ Y')).hom ≫ Y ◁ (α_ X X' Y').inv)

/-- The highest level: the cap of `X` with the coupon `f` between the strands `Y` and `Y'`. -/
def capLevel (θ : 𝟭 C ≅ 𝟭 C) (V : C) {X X' : C} (Y Y' : C) (f : X' ⟶ Xᘁ) :
    V ⊗ Y ⊗ (X ⊗ X') ⊗ Y' ⟶ V ⊗ Y ⊗ Y' ⊗ 𝟙_ C :=
  V ◁ Y ◁ ((X ◁ f ≫ rightEval θ X) ▷ Y' ≫ (λ_ Y').hom ≫ (ρ_ Y').inv)

/-- **The three levels give the loop**, with the coupons on its two arcs. -/
@[reassoc]
theorem levels_eq_loopWord (θ : 𝟭 C ≅ 𝟭 C) (V : C) {X X' Y Y' : C} (f : X' ⟶ Xᘁ)
    (g : Yᘁ ⟶ Y') :
    cupLevel V X X' g ≫ crossingLevel V X X' Y Y' ≫ capLevel θ V Y Y' f =
      V ◁ X ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V X Y ≫ V ◁ Y ◁ (g ▷ 𝟙_ C) := by
  rw [cupLevel, crossingLevel, capLevel, loopWord]
  change _ = V ◁ (X ◁ (f ▷ 𝟙_ C)) ≫
    V ◁ (X ◁ (ρ_ Xᘁ).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ Yᘁ).inv) ≫ V ◁ (Y ◁ (g ▷ 𝟙_ C))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]
  refine congrArg (V ◁ ·) ?_
  dsimp only [loopMap]
  have hcr : (X ⊗ Y) ◁ (g ▷ X') ≫ ((β_ X Y).hom ⊗ₘ (β_ Y' X').hom) ≫ (Y ⊗ X) ◁ (f ▷ Y') =
      (X ⊗ Y) ◁ (Yᘁ ◁ f) ≫ ((β_ X Y).hom ⊗ₘ (β_ Yᘁ Xᘁ).hom) ≫ (Y ⊗ X) ◁ (Xᘁ ◁ g) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    refine congrArg ((β_ X Y).hom ⊗ₘ ·) ?_
    simp only [id_tensorHom]
    rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange,
      BraidedCategory.braiding_naturality_right_assoc]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y Yᘁ ▷ X') ⊗≫
        ((X ⊗ Y) ◁ (g ▷ X') ≫ ((β_ X Y).hom ⊗ₘ (β_ Y' X').hom) ≫ (Y ⊗ X) ◁ (f ▷ Y')) ⊗≫
        Y ◁ (rightEval θ X ▷ Y') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y Yᘁ ▷ X' ≫ (Y ⊗ Yᘁ) ◁ f) ⊗≫
        ((β_ X Y).hom ⊗ₘ (β_ Yᘁ Xᘁ).hom) ⊗≫
        Y ◁ ((X ⊗ Xᘁ) ◁ g ≫ rightEval θ X ▷ Y') ⊗≫ 𝟙 _ := by
      rw [hcr]
      monoidal
    _ = _ := by
      rw [← whisker_exchange (η_ Y Yᘁ) f, whisker_exchange (rightEval θ X) g]
      monoidal

end BordismPresentation.ModularFunctor

end
