import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CollageBicategory
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.HomSquare
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.MiddleExchange

/-!
# Exchanges of middle factors over a morphism of collages

The exchange along a crossing of the middle factors of a composite of four cells lies over the
exchange along a crossing that it lies over.

## Main results

* `BraidedDualizability.BrTensModel.LiesOver.middleExchange`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' : Collage k Q}
  {F : CollageHom B B'}

/-- The exchange along a crossing lies over the exchange along one that it lies over. -/
theorem LiesOver.middleExchange {p q r r' s t : Q} {e : p ≤ q} {g : q ≤ r} {h : r ≤ s}
    {g₁ : q ≤ r'} {h₁ : r' ≤ s} {e' : s ≤ t}
    {X : B.Cell p q e} {Y : B.Cell q r g} {Z : B.Cell r s h} {Y₁ : B.Cell q r' g₁}
    {Z₁ : B.Cell r' s h₁} {W : B.Cell s t e'} {X' : B'.Cell p q e} {Y' : B'.Cell q r g}
    {Z' : B'.Cell r s h} {Y₁' : B'.Cell q r' g₁} {Z₁' : B'.Cell r' s h₁}
    {W' : B'.Cell s t e'} (x : X' ⟶ (F.app p q e).obj X) (y : Y' ⟶ (F.app q r g).obj Y)
    (z : Z' ⟶ (F.app r s h).obj Z) (y₁ : Y₁' ⟶ (F.app q r' g₁).obj Y₁)
    (z₁ : Z₁' ⟶ (F.app r' s h₁).obj Z₁) (w : W' ⟶ (F.app s t e').obj W)
    {γ' : B'.mul g h Y' Z' ⟶ B'.mul g₁ h₁ Y₁' Z₁'} {γ : B.mul g h Y Z ⟶ B.mul g₁ h₁ Y₁ Z₁}
    (c : LiesOver F (pairMap F g h y z) (pairMap F g₁ h₁ y₁ z₁) γ' γ) :
    LiesOver F (pairMap F (e.trans g) (h.trans e') (pairMap F e g x y) (pairMap F h e' z w))
      (pairMap F (e.trans g₁) (h₁.trans e') (pairMap F e g₁ x y₁) (pairMap F h₁ e' z₁ w))
      (BrTensModel.middleExchange (B := CollagePoints B') (a := ⟨p⟩) (b := ⟨q⟩) (c := ⟨r⟩)
        (c' := ⟨r'⟩) (d := ⟨s⟩) (e := ⟨t⟩) (CollageArrow.mk e X') (g := (CollageArrow.mk g Y'))
          (h := (CollageArrow.mk h Z'))
        (g' := (CollageArrow.mk g₁ Y₁')) (h' := (CollageArrow.mk h₁ Z₁')) γ'
          (CollageArrow.mk e' W'))
      (BrTensModel.middleExchange (B := CollagePoints B) (a := ⟨p⟩) (b := ⟨q⟩) (c := ⟨r⟩)
        (c' := ⟨r'⟩) (d := ⟨s⟩) (e := ⟨t⟩) (CollageArrow.mk e X) (g := (CollageArrow.mk g Y))
          (h := (CollageArrow.mk h Z))
        (g' := (CollageArrow.mk g₁ Y₁)) (h' := (CollageArrow.mk h₁ Z₁)) γ (CollageArrow.mk e' W)) :=
  (LiesOver.assoc x y (pairMap F h e' z w)).comp
    ((((LiesOver.assoc y z w).symm).comp
        ((c.mulRight w).comp (LiesOver.assoc y₁ z₁ w))).mulLeft x |>.comp
      (LiesOver.assoc x y₁ (pairMap F h₁ e' z₁ w)).symm)

end BraidedDualizability.BrTensModel

end
