import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# Turning elbows by braidings

Elbows composed with braidings are elbows in the other order of their ends: their saddles, circles
and zigzags come from those of the first elbows. In the oriented presentation the turned elbow
cells are obtained in this way.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

variable {a b : B}

/-- A circle through braided elbows is a circle. -/
abbrev circleTurn (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) :
    (c ≫ braiding a b) ≫ (braiding b a ≫ e) ≅ c ≫ e :=
  let β := braiding a b
  let β' := braiding b a
  α_ c β (β' ≫ e) ≪≫ whiskerLeftIso c
    ((α_ β β' e).symm ≪≫ whiskerRightIso (syllepsis a b).symm e ≪≫ λ_ e)

/-- Saddles on turned elbows, from saddles on the elbows. -/
abbrev saddleTurn {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
    (p : CellPair (e ≫ c) (𝟙 (tensorObj a b))) :
    CellPair ((braiding b a ≫ e) ≫ (c ≫ braiding a b)) (𝟙 (tensorObj b a)) :=
  let β := braiding b a
  let β' := braiding a b
  ⟨𝟙 ((β ≫ e) ≫ (c ≫ β')) ⊗≫ β ◁ p.hom ▷ β' ⊗≫ (syllepsis b a).inv,
    (syllepsis b a).hom ⊗≫ β ◁ p.inv ▷ β' ⊗≫ 𝟙 ((β ≫ e) ≫ (c ≫ β'))⟩

/-- A zigzag depends only on the 2-isomorphism classes of its elbows. -/
abbrev zigzagFstCongr {e e₁ : tensorObj a b ⟶ unit} {c c₁ : unit ⟶ tensorObj b a} (i : e ≅ e₁)
    (j : c ≅ c₁) : zigzagFst e c ≅ zigzagFst e₁ c₁ :=
  whiskerLeftIso _ (whiskerRightIso (tensorIso (Iso.refl _) j) _ ≪≫ whiskerLeftIso _
    (whiskerLeftIso _ (whiskerRightIso (tensorIso i (Iso.refl _)) _)))

/-- A zigzag depends only on the 2-isomorphism classes of its elbows. -/
abbrev zigzagSndCongr {e e₁ : tensorObj a b ⟶ unit} {c c₁ : unit ⟶ tensorObj b a} (i : e ≅ e₁)
    (j : c ≅ c₁) : zigzagSnd e c ≅ zigzagSnd e₁ c₁ :=
  let α := (associator b a b).hom
  let r := (rightUnitor b).inv
  let k := Iso.refl (𝟙 b)
  whiskerLeftIso _ (whiskerRightIso (tensorIso j k) (α ≫ tensorHom (𝟙 b) e ≫ r) ≪≫
    whiskerLeftIso _ (whiskerLeftIso α (whiskerRightIso (tensorIso k i) r)))

/-- A coevaluation braided twice. -/
abbrev coevBraidTwice (c : unit ⟶ tensorObj a b) :
    c ≅ (c ≫ braiding a b) ≫ braiding b a :=
  (ρ_ c).symm ≪≫ whiskerLeftIso c (syllepsis a b) ≪≫ (α_ _ _ _).symm

/-- An evaluation braided twice. -/
abbrev evBraidTwice (e : tensorObj a b ⟶ unit) :
    e ≅ braiding a b ≫ braiding b a ≫ e :=
  (λ_ e).symm ≪≫ whiskerRightIso (syllepsis a b) e ≪≫ α_ _ _ _

/-- Elbow cells on the turned elbows, from saddles, a circle and cusps on the first ones. -/
abbrev ElbowCells.ofFirst {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
    (saddle : CellPair (e ≫ c) (𝟙 (tensorObj a b))) (cup : 𝟙 unit ⟶ c ≫ e)
    (cap : c ≫ e ⟶ 𝟙 unit) (fst : CellPair (zigzagFst e (c ≫ braiding a b)) (𝟙 a))
    (snd : CellPair (zigzagSnd e (c ≫ braiding a b)) (𝟙 b)) :
    ElbowCells a b e c (braiding b a ≫ e) (c ≫ braiding a b) :=
  let e' := braiding b a ≫ e
  let c' := c ≫ braiding a b
  { saddle := saddle
    saddle' := saddleTurn saddle
    cup := cup
    cap := cap
    cuspFst := fst
    cuspSnd := snd
    cuspFst' := fst.congr
      (zigzagSndCongr (Iso.refl e') (coevBraidTwice c) ≪≫ zigzagFlip e c') (Iso.refl _)
    cuspSnd' := snd.congr
      ((zigzagFlip e' c).symm ≪≫ zigzagSndCongr (evBraidTwice e).symm (Iso.refl c'))
      (Iso.refl _)
    cup' := cup ≫ (circleTurn e c).inv
    cap' := (circleTurn e c).hom ≫ cap }

end Canon.Bord2
