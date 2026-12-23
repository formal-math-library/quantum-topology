import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Substitution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented

/-!
# The comparisons of zigzags are natural in the elbows

The cell from a turned zigzag to a zigzag, and the cell between the two sides of a swallowtail, are
pasted from structure cells, so they commute with isomorphisms of the elbows.

## Main results

* `Bord2.zigzagFlip_natural`, `Bord2.zigzagCoevIso_natural`.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Unoriented (Elbow ptWord)

/-- The computad of two elbows on one letter, without 2-morphisms. -/
@[reducible]
def twoElbows : SymmetricMonoidalComputad.{0} where
  Obj := Unit
  Hom := Elbow
  Hom₂ _ _ := PEmpty

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {x : M}
  {e e₁ : tensorObj x x ⟶ unit} {c c₁ : unit ⟶ tensorObj x x}

/-- Two elbows on an object as values of those of the computad. -/
@[reducible]
def twoElbowsHom (e : tensorObj x x ⟶ unit) (c : unit ⟶ tensorObj x x) :
    ∀ {v w : Word Unit}, Elbow v w → (v.eval (fun _ => x) ⟶ w.eval (fun _ => x))
  | _, _, .ev => e
  | _, _, .coev => c

/-- Isomorphisms of the two elbows. -/
@[reducible]
def twoElbowsIso (i : e ≅ e₁) (j : c ≅ c₁) : ∀ {v w : Word Unit} (f : Elbow v w),
    twoElbowsHom e c f ≅ twoElbowsHom e₁ c₁ f
  | _, _, .ev => i
  | _, _, .coev => j

/-- The letter. -/
abbrev freePoint : twoElbows.freePresentation.Free := ⟨ptWord⟩

/-- The evaluation of the computad. -/
abbrev freeEv : tensorObj freePoint freePoint ⟶ (unit : twoElbows.freePresentation.Free) :=
  Free.ofHom (P := twoElbows.freePresentation) Elbow.ev

/-- The coevaluation of the computad. -/
abbrev freeCoev : (unit : twoElbows.freePresentation.Free) ⟶ tensorObj freePoint freePoint :=
  Free.ofHom (P := twoElbows.freePresentation) Elbow.coev

/-- A pasting of structure cells on the elbows commutes with isomorphisms of them. -/
theorem evalCell_twoElbows_natural (i : e ≅ e₁) (j : c ≅ c₁)
    {a b : twoElbows.freePresentation.Free} {f g : a ⟶ b} (η : f ⟶ g) :
    Free.evalCell (⟨⟨fun _ => x, twoElbowsHom e c, fun η => η.elim⟩, fun h => h.elim⟩ :
        twoElbows.freePresentation.Model M) η ≫
      (evalHomIso (twoElbowsIso i j) g).hom =
    (evalHomIso (twoElbowsIso i j) f).hom ≫
      Free.evalCell (⟨⟨fun _ => x, twoElbowsHom e₁ c₁, fun η => η.elim⟩, fun h => h.elim⟩ :
        twoElbows.freePresentation.Model M) η :=
  Quotient.inductionOn η fun P => eval₂_natural (twoElbowsIso i j) P

/-- The zigzag on the second letter, as a sentence in two elbows. -/
abbrev sndZigzagSentence (f : Sentence Elbow (.tensor ptWord ptWord) .unit)
    (g : Sentence Elbow .unit (.tensor ptWord ptWord)) : Sentence Elbow ptWord ptWord :=
  .comp (.leftUnitorInv ptWord) (.comp (.tensor g (.id ptWord))
    (.comp (.assoc ptWord ptWord ptWord)
      (.comp (.tensor (.id ptWord) f) (.rightUnitorInv ptWord))))

/-- The values of the zigzag of two isomorphic pairs of elbows. -/
theorem evalHomIso_zigzagSentence (i : e ≅ e₁) (j : c ≅ c₁) :
    (evalHomIso (twoElbowsIso i j) Unoriented.zigzagSentence).hom =
      (zigzagFstCongr i j).hom := by
  simp only [evalHomIso_comp, evalHomIso_tensor, evalHomIso_of]
  simp only [evalHomIso, substituteIso, Iso.trans_hom, Iso.trans_refl, Iso.refl_symm,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The values of the second zigzag of two pairs of isomorphic turned elbows. -/
theorem evalHomIso_sndZigzagSentence (i : e ≅ e₁) (j : c ≅ c₁) :
    (evalHomIso (twoElbowsIso i j) (sndZigzagSentence
        (.comp (.braiding ptWord ptWord) Unoriented.evSentence)
        (.comp Unoriented.coevSentence (.braiding ptWord ptWord)))).hom =
      (zigzagSndCongr (whiskerLeftIso (braiding x x) i)
        (whiskerRightIso j (braiding x x))).hom := by
  simp only [evalHomIso_comp, evalHomIso_tensor, evalHomIso_of]
  simp only [evalHomIso, substituteIso, Iso.trans_hom, Iso.trans_refl, Iso.refl_symm,
    whiskerLeftIso_hom, whiskerRightIso_hom, refl_whiskerRight_trans, trans_whiskerLeft_refl]

/-- The values of a coevaluation followed by the first zigzag beside a strand. -/
theorem evalHomIso_coevFst (i : e ≅ e₁) (j : c ≅ c₁) :
    (evalHomIso (twoElbowsIso i j) (.comp Unoriented.coevSentence
        (.tensor (.id ptWord) Unoriented.zigzagSentence))).hom =
      (whiskerRightIso j _ ≪≫
        whiskerLeftIso c₁ (tensorIso (Iso.refl (𝟙 x)) (zigzagFstCongr i j))).hom := by
  simp only [evalHomIso_comp, evalHomIso_tensor, evalHomIso_of]
  simp only [evalHomIso, substituteIso, Iso.trans_hom, Iso.trans_refl, Iso.refl_symm,
    whiskerLeftIso_hom, whiskerRightIso_hom, refl_whiskerRight_trans, trans_whiskerLeft_refl]

/-- The values of a coevaluation followed by the second zigzag beside a strand. -/
theorem evalHomIso_coevSnd (i : e ≅ e₁) (j : c ≅ c₁) :
    (evalHomIso (twoElbowsIso i j) (.comp Unoriented.coevSentence
        (.tensor (sndZigzagSentence Unoriented.evSentence Unoriented.coevSentence)
          (.id ptWord)))).hom =
      (whiskerRightIso j _ ≪≫
        whiskerLeftIso c₁ (tensorIso (zigzagSndCongr i j) (Iso.refl (𝟙 x)))).hom := by
  simp only [evalHomIso_comp, evalHomIso_tensor, evalHomIso_of]
  simp only [evalHomIso, substituteIso, Iso.trans_hom, Iso.trans_refl, Iso.refl_symm,
    whiskerLeftIso_hom, whiskerRightIso_hom, refl_whiskerRight_trans, trans_whiskerLeft_refl]

set_option maxHeartbeats 4000000 in
-- The values of composites of structure cells are unfolded.
/-- The cell from a turned zigzag to a zigzag is natural in the elbows. -/
theorem zigzagFlip_natural (i : e ≅ e₁) (j : c ≅ c₁) :
    (zigzagFlip e c).hom ≫ (zigzagFstCongr i j).hom =
      (zigzagSndCongr (whiskerLeftIso (braiding x x) i) (whiskerRightIso j (braiding x x))).hom ≫
        (zigzagFlip e₁ c₁).hom := by
  have h := evalCell_twoElbows_natural i j
    (zigzagFlip (a := freePoint) (b := freePoint) freeEv freeCoev).hom
  exact ((congrArg (_ ≫ ·) (evalHomIso_zigzagSentence i j)).symm.trans
    (h.trans (congrArg (· ≫ _) (evalHomIso_sndZigzagSentence i j))))

set_option maxHeartbeats 4000000 in
-- The values of composites of structure cells are unfolded.
/-- The cell between the sides of a swallowtail is natural in the elbows. -/
theorem zigzagCoevIso_natural (i : e ≅ e₁) (j : c ≅ c₁) :
    (zigzagCoevIso e c).hom ≫
        (whiskerRightIso j _ ≪≫
          whiskerLeftIso c₁ (tensorIso (zigzagSndCongr i j) (Iso.refl (𝟙 x)))).hom =
      (whiskerRightIso j _ ≪≫
          whiskerLeftIso c₁ (tensorIso (Iso.refl (𝟙 x)) (zigzagFstCongr i j))).hom ≫
        (zigzagCoevIso e₁ c₁).hom := by
  have h := evalCell_twoElbows_natural i j
    (zigzagCoevIso (a := freePoint) (b := freePoint) freeEv freeCoev).hom
  exact ((congrArg (_ ≫ ·) (evalHomIso_coevSnd i j)).symm.trans
    (h.trans (congrArg (· ≫ _) (evalHomIso_coevFst i j))))

end Canon.Bord2
