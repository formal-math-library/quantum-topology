/-
The universal coaction of the coend of a monoidal category with duals.
-/
import Canon.TensorCat.CoendHopfPairing

/-!
# The universal coaction of a coend

The coend `F = ∫^Y Y* ⊗ Y` of a monoidal category with duals coacts on every object `Y`: the strand
of `Y*` in the component `Y* ⊗ Y ⟶ F` is bent to the front.

## Main definition

* `Published3.universalCoaction h`: the natural transformation with the components `Y ⟶ Y ⊗ F`.
-/

namespace Published3

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The **universal coaction** of the coend `F = ∫^Y Y* ⊗ Y` of a monoidal category with duals on
its objects.  It is the natural transformation `δ_Y = (Y ⊗ i_Y) ∘ (coev_Y ⊗ Y) : Y ⟶ Y ⊗ F`, where
`i_Y : Y* ⊗ Y ⟶ F` is the universal dinatural family.

Convention: the source's left dual `Y*`, with `Y* ⊗ Y ⟶ 𝟙`, is the right dual `Yᘁ` of Mathlib; the other duals are not needed.

See more: bruguieres-virelizier-quantum-double-hopf p.45 -/
def universalCoaction {F : C} {i : ∀ Y : C, (Yᘁ : C) ⊗ Y ⟶ F}
    (h : TensorCat.IsRightDualCoend F i) : 𝟭 C ⟶ tensorRight F where
  app Y := (λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom ≫ Y ◁ i Y
  naturality V W f := by
    change f ≫ (λ_ W).inv ≫ η_ W Wᘁ ▷ W ≫ (α_ W Wᘁ W).hom ≫ W ◁ i W =
      ((λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ i V) ≫ f ▷ F
    symm
    calc
      _ = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ V ⊗≫ (V ◁ i V ≫ f ▷ F) := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ≫ f ▷ Vᘁ) ▷ V ⊗≫ W ◁ i V := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ η_ W Wᘁ ▷ V ⊗≫ W ◁ (fᘁ ▷ V ≫ i V) := by
        rw [← coevaluation_comp_rightAdjointMate]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ W Wᘁ ▷ V ≫ (W ⊗ Wᘁ) ◁ f) ⊗≫ W ◁ i W := by
        rw [h.dinatural]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

end Published3
