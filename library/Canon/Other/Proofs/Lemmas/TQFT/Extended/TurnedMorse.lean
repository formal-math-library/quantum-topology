import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# The Morse relations on braided elbows

If the saddles and circle on two elbows satisfy the 2D Morse relations, so do those induced on
the elbows composed with braidings: the double braidings which they insert cancel by the syllepsis.

## Main results

* `Bord2.ElbowCells.morseRelation_eq_of_first`: all Morse relations, from those of the first elbows.
-/

namespace Canon.Bord2.ElbowCells

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b : B}
  {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  (p : CellPair (e ≫ c) (𝟙 (tensorObj a b))) (cup : 𝟙 unit ⟶ c ≫ e) (cap : c ≫ e ⟶ 𝟙 unit)
  (fst : CellPair (zigzagFst e (c ≫ braiding a b)) (𝟙 a))
  (snd : CellPair (zigzagSnd e (c ≫ braiding a b)) (𝟙 b))

/-- A cup and a saddle cancel on the braided coevaluation. -/
theorem cupSaddle_turn_ofFirst (h : (ofFirst p cup cap fst snd).cupSaddle = 𝟙 c) :
    (ofFirst p cup cap fst snd).turn.cupSaddle = 𝟙 (c ≫ braiding a b) := by
  have sm := (braiding_syllepsis b a).2
  simp only [ElbowCells.cupSaddle, circleTurn, Iso.trans_inv,
    Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
        CellPair.hom] at h ⊢
  calc _ = 𝟙 _ ⊗≫ cup ▷ (c ≫ braiding a b) ⊗≫
        c ◁ ((syllepsis a b).hom ▷ (e ≫ c) ≫ (braiding a b ≫ braiding b a) ◁ p.1) ▷ braiding a b ⊗≫
        c ◁ braiding a b ◁ (syllepsis b a).inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ c).inv ≫ cup ▷ c ⊗≫ c ◁ p.1 ≫ (ρ_ c).hom) ▷ braiding a b ⊗≫
        c ◁ ((λ_ (braiding a b)).inv ≫ (syllepsis a b).hom ▷ braiding a b ≫ (α_ _ _ _).hom ≫
          braiding a b ◁ (syllepsis b a).inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h, sm]; bicategory

/-- A cup and a saddle cancel on the braided evaluation. -/
theorem cupSaddleEv_turn_ofFirst (h : (ofFirst p cup cap fst snd).cupSaddleEv = 𝟙 e) :
    (ofFirst p cup cap fst snd).turn.cupSaddleEv = 𝟙 (braiding b a ≫ e) := by
  have sm := (braiding_syllepsis a b).1
  simp only [ElbowCells.cupSaddleEv, circleTurn, Iso.trans_inv,
    Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
        CellPair.hom] at h ⊢
  calc _ = 𝟙 _ ⊗≫ braiding b a ◁ e ◁ cup ⊗≫
        braiding b a ◁ ((e ≫ c) ◁ (syllepsis a b).hom ≫ p.1 ▷ (braiding a b ≫ braiding b a)) ▷ e ⊗≫
        (syllepsis b a).inv ▷ (braiding b a ≫ e) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ braiding b a ◁ ((ρ_ e).inv ≫ e ◁ cup ⊗≫ p.1 ▷ e ≫ (λ_ e).hom) ⊗≫
        ((ρ_ (braiding b a)).inv ≫ braiding b a ◁ (syllepsis a b).hom ≫ (α_ _ _ _).inv ≫
          (syllepsis b a).inv ▷ braiding b a ≫ (λ_ _).hom) ▷ e ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [h, sm]; bicategory

/-- A saddle and a cap cancel on the braided coevaluation. -/
theorem saddleCap_turn_ofFirst (h : (ofFirst p cup cap fst snd).saddleCap = 𝟙 c) :
    (ofFirst p cup cap fst snd).turn.saddleCap = 𝟙 (c ≫ braiding a b) := by
  have sm := (braiding_syllepsis b a).1
  simp only [ElbowCells.saddleCap, circleTurn, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        CellPair.inv] at h ⊢
  calc _ = 𝟙 _ ⊗≫ c ◁ braiding a b ◁ (syllepsis b a).hom ⊗≫
        c ◁ ((braiding a b ≫ braiding b a) ◁ p.2 ≫ (syllepsis a b).inv ▷ (e ≫ c)) ▷ braiding a b ⊗≫
        cap ▷ (c ≫ braiding a b) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((ρ_ (braiding a b)).inv ≫ braiding a b ◁ (syllepsis b a).hom ≫
          (α_ _ _ _).inv ≫ (syllepsis a b).inv ▷ braiding a b ≫ (λ_ _).hom) ⊗≫
        ((ρ_ c).inv ≫ c ◁ p.2 ⊗≫ cap ▷ c ≫ (λ_ c).hom) ▷ braiding a b ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [h, sm]; bicategory

/-- A saddle and a cap cancel on the braided evaluation. -/
theorem saddleCapEv_turn_ofFirst (h : (ofFirst p cup cap fst snd).saddleCapEv = 𝟙 e) :
    (ofFirst p cup cap fst snd).turn.saddleCapEv = 𝟙 (braiding b a ≫ e) := by
  have sm := (braiding_syllepsis a b).2
  simp only [ElbowCells.saddleCapEv, circleTurn, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        CellPair.inv] at h ⊢
  calc _ = 𝟙 _ ⊗≫ (syllepsis b a).hom ▷ (braiding b a ≫ e) ⊗≫
        braiding b a ◁ (p.2 ▷ (braiding a b ≫ braiding b a) ≫ (e ≫ c) ◁ (syllepsis a b).inv) ▷ e ⊗≫
        braiding b a ◁ e ◁ cap ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ (braiding b a)).inv ≫ (syllepsis b a).hom ▷ braiding b a ≫ (α_ _ _ _).hom ≫
          braiding b a ◁ (syllepsis a b).inv ≫ (ρ_ _).hom) ▷ e ⊗≫
        braiding b a ◁ ((λ_ e).inv ≫ p.2 ▷ e ⊗≫ e ◁ cap ≫ (ρ_ e).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h, sm]; bicategory

/-- The Morse relations hold if those of the first elbows do. -/
theorem morseRelation_eq_of_first (h₁ : (ofFirst p cup cap fst snd).cupSaddle = 𝟙 c)
    (h₂ : (ofFirst p cup cap fst snd).cupSaddleEv = 𝟙 e)
    (h₃ : (ofFirst p cup cap fst snd).saddleCap = 𝟙 c)
    (h₄ : (ofFirst p cup cap fst snd).saddleCapEv = 𝟙 e)
    {x y : B} {k l : x ⟶ y} {η θ : k ⟶ l}
    (h : (ofFirst p cup cap fst snd).MorseRelation η θ) : η = θ := by
  cases h with
  | cupSaddle => exact h₁
  | cupSaddleEv => exact h₂
  | saddleCap => exact h₃
  | saddleCapEv => exact h₄
  | cupSaddleTurned => exact cupSaddle_turn_ofFirst p cup cap fst snd h₁
  | cupSaddleEvTurned => exact cupSaddleEv_turn_ofFirst p cup cap fst snd h₂
  | saddleCapTurned => exact saddleCap_turn_ofFirst p cup cap fst snd h₃
  | saddleCapEvTurned => exact saddleCapEv_turn_ofFirst p cup cap fst snd h₄

end Canon.Bord2.ElbowCells
