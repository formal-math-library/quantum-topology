import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CuspSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Colouring

/-!
# Oriented sentences with the negative point second at every elbow

An elbow with the negative point first is one with the positive point first composed with a
braiding, isomorphic to it by a symmetry cell. So a signed sentence has the value of a sentence of
the oriented presentation read in the unoriented bicategory, and a pasting of cusps and symmetry
cells becomes a pasting of oriented cusps, conjugated by symmetry cells.

## Main definitions

* `Bord2.Unoriented.straightenElbow`: an elbow as an oriented sentence.
* `Bord2.Unoriented.orientedReading`: the oriented cusps read in the unoriented bicategory.

## Main results

* `Bord2.Unoriented.exists_straighten`: signed pastings are conjugate to oriented cusp pastings.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Oriented (Point plusWord minusWord)

/-- The evaluation and the twisted evaluation, isomorphic by symmetry cells. -/
def evTurn : evHom ≅ braiding point point ≫ evHom where
  hom := genCell .evTwist
  inv := genCell .evUntwist
  hom_inv_id := presented_eq .evTwistUntwist
  inv_hom_id := presented_eq .evUntwistTwist

/-- The coevaluation and the twisted coevaluation, isomorphic by symmetry cells. -/
def coevTurn : coevHom ≅ coevHom ≫ braiding point point where
  hom := genCell .coevTwist
  inv := genCell .coevUntwist
  hom_inv_id := presented_eq .coevTwistUntwist
  inv_hom_id := presented_eq .coevUntwistTwist

/-- The zigzag of the point, invertible by cusps. -/
def pointCuspIso : zigzagFst evHom coevHom ≅ 𝟙 point where
  hom := genCell .cuspDeath
  inv := genCell .cuspBirth
  hom_inv_id := presented_eq .cuspInversion
  inv_hom_id := presented_eq .cuspInversion'

/-- An elbow with signs as an oriented sentence: a braiding turns an elbow with the negative point
first. -/
def straightenElbow : ∀ {a b : Word Point}, SignedElbow a b → Sentence Oriented.Elbow a b
  | _, _, @SignedElbow.ev .plus .minus _ => Oriented.evSentence
  | _, _, @SignedElbow.ev .minus .plus _ => .comp (.braiding minusWord plusWord) Oriented.evSentence
  | _, _, @SignedElbow.coev .plus .minus _ => Oriented.coevSentence
  | _, _, @SignedElbow.coev .minus .plus _ => Oriented.coevTurned
  | _, _, @SignedElbow.ev .plus .plus h => absurd rfl h
  | _, _, @SignedElbow.ev .minus .minus h => absurd rfl h
  | _, _, @SignedElbow.coev .plus .plus h => absurd rfl h
  | _, _, @SignedElbow.coev .minus .minus h => absurd rfl h

/-- An oriented elbow read in the unoriented bicategory. -/
@[reducible]
def readElbow : ∀ {a b : Word Point}, Oriented.Elbow a b →
    (a.eval (fun _ => point) ⟶ b.eval (fun _ => point))
  | _, _, .ev => evHom
  | _, _, .coev => coevHom

/-- An elbow and its straightened sentence, isomorphic by symmetry cells. -/
def straightenElbowIso : ∀ {a b : Word Point} (f : SignedElbow a b),
    forgetSigns.hom f ≅ (straightenElbow f).eval (fun _ => point) readElbow
  | _, _, @SignedElbow.ev .plus .minus _ => Iso.refl _
  | _, _, @SignedElbow.ev .minus .plus _ => evTurn
  | _, _, @SignedElbow.coev .plus .minus _ => Iso.refl _
  | _, _, @SignedElbow.coev .minus .plus _ => coevTurn
  | _, _, @SignedElbow.ev .plus .plus h => absurd rfl h
  | _, _, @SignedElbow.ev .minus .minus h => absurd rfl h
  | _, _, @SignedElbow.coev .plus .plus h => absurd rfl h
  | _, _, @SignedElbow.coev .minus .minus h => absurd rfl h

/-- The cusp of the positive point read in the unoriented bicategory. -/
def plusCuspIso : zigzagFst evHom (coevHom ≫ braiding point point) ≅ 𝟙 point :=
  (zigzagFstCongr (Iso.refl _) coevTurn).symm ≪≫ pointCuspIso

/-- The zigzag on the negative point, with the turned coevaluation, is that on the positive one
with the turned evaluation. -/
def turnedZigzagIso : zigzagFst (braiding point point ≫ evHom) coevHom ≅
    zigzagSnd evHom (coevHom ≫ braiding point point) :=
  (zigzagFlip (braiding point point ≫ evHom) coevHom).symm ≪≫
    zigzagSndCongr (evBraidTwice evHom).symm (Iso.refl _)

/-- The cusp of the negative point read in the unoriented bicategory. -/
def minusCuspIso : zigzagSnd evHom (coevHom ≫ braiding point point) ≅ 𝟙 point :=
  turnedZigzagIso.symm ≪≫ (zigzagFstCongr evTurn (Iso.refl _)).symm ≪≫ pointCuspIso

/-- An oriented cusp read in the unoriented bicategory. -/
@[reducible]
def readCusp : ∀ {a b : Word Point} {f g : Sentence Oriented.Elbow a b} (η : Oriented.Cell f g),
    Oriented.IsCusp η →
      (f.eval (fun _ => point) readElbow ⟶ g.eval (fun _ => point) readElbow)
  | _, _, _, _, .cuspPlusDeath, _ => plusCuspIso.hom
  | _, _, _, _, .cuspPlusBirth, _ => plusCuspIso.inv
  | _, _, _, _, .cuspMinusDeath, _ => minusCuspIso.hom
  | _, _, _, _, .cuspMinusBirth, _ => minusCuspIso.inv
  | _, _, _, _, .circleBirth, h => nomatch h
  | _, _, _, _, .circleDeath, h => nomatch h
  | _, _, _, _, .saddle, h => nomatch h
  | _, _, _, _, .saddle', h => nomatch h

/-- The oriented cusps read in the unoriented bicategory. -/
@[reducible]
def orientedReading : (restrictComputad Oriented.cusps).Interpretation presentation.Free where
  obj _ := point
  hom := readElbow
  hom₂ η := readCusp η.1 η.2

/-- The oriented elbows and cusps. -/
abbrev orientedCusps : SymmetricMonoidalComputad.{0} := restrictComputad Oriented.cusps

/-- A pasting of coherence cells on the oriented elbows has the value of a paragraph. -/
theorem exists_paragraph_evalCell
    {a b : orientedCusps.freePresentation.Free} {f g : a ⟶ b} (η : f ⟶ g) :
    ∃ π : orientedCusps.Paragraph f g, orientedReading.eval₂ π =
      evalCell (⟨orientedReading, fun h => h.elim⟩ :
        orientedCusps.freePresentation.Model presentation.Free) η :=
  Quotient.inductionOn η fun π => ⟨π, rfl⟩

set_option maxHeartbeats 4000000 in
-- The value of a composite of structure cells is unfolded.
/-- The comparison of the zigzags with turned elbows is the value of paragraphs. -/
theorem exists_paragraph_turnedZigzagIso :
    (∃ π : orientedCusps.Paragraph
        ((signedZigzag (p := Point.minus) (q := .plus) nofun).substitute straightenElbow)
        Oriented.zigzagMinus, orientedReading.eval₂ π = turnedZigzagIso.hom) ∧
      ∃ π : orientedCusps.Paragraph Oriented.zigzagMinus
        ((signedZigzag (p := Point.minus) (q := .plus) nofun).substitute straightenElbow),
          orientedReading.eval₂ π = turnedZigzagIso.inv :=
  let e := Free.ofHom (P := orientedCusps.freePresentation)
    (a := .tensor plusWord minusWord) Oriented.Elbow.ev
  let c := Free.ofHom (P := orientedCusps.freePresentation)
    (b := .tensor plusWord minusWord) Oriented.Elbow.coev
  let i := (zigzagFlip (a := Free.mk (P := orientedCusps.freePresentation)
    minusWord) (b := Free.mk plusWord) (braiding _ _ ≫ e) c).symm ≪≫
    zigzagSndCongr (evBraidTwice e).symm (Iso.refl _)
  ⟨(exists_paragraph_evalCell i.hom).imp fun _ h => h.trans (by unfold turnedZigzagIso; rfl),
    (exists_paragraph_evalCell i.inv).imp fun _ h => h.trans (by unfold turnedZigzagIso; rfl)⟩

/-- The symmetry cells of an elbow compose to the syllepsis. -/
theorem turn_twice : evTurn ≪≫ whiskerLeftIso (braiding point point) evTurn = evBraidTwice evHom ∧
    coevTurn ≪≫ whiskerRightIso coevTurn (braiding point point) = coevBraidTwice coevHom :=
  ⟨Iso.ext (presented_eq .evTwistTwice), Iso.ext (presented_eq .coevTwistTwice)⟩

/-- The comparison of a zigzag with signs is that of its two elbows. -/
theorem substituteIso_signedZigzag {p q : Point} (h : p ≠ q) :
    substituteIso (hom' := readElbow) straightenElbow straightenElbowIso (signedZigzag h) =
      zigzagFstCongr (straightenElbowIso (.ev h)) (straightenElbowIso (.coev h.symm)) := by
  ext
  simp only [substituteIso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The first half of a composite of two isomorphisms, from the whole. -/
theorem comp_hom_eq {C : Type*} [Category C] {x y z : C} {i : x ≅ y} {j : y ≅ z} {k : x ≅ z}
    (h : i ≪≫ j = k) : i.inv = j.hom ≫ k.inv := by
  rw [← h]; simp

/-- A cusp or symmetry cell with signs is conjugate to an oriented cusp pasting. -/
theorem exists_straighten_cell : ∀ {a b : Word Point} {f g : Sentence SignedElbow a b}
    (η : SignedCell f g), ∃ π : orientedCusps.Paragraph
      (f.substitute straightenElbow) (g.substitute straightenElbow),
    forgetSigns.hom₂ η ≫
        (substituteIso (hom' := readElbow) straightenElbow straightenElbowIso g).hom =
      (substituteIso (hom' := readElbow) straightenElbow straightenElbowIso f).hom ≫
        orientedReading.eval₂ π
  | _, _, _, _, @SignedCell.cuspDeath .plus .minus _ => by
    refine ⟨.of ⟨.cuspPlusDeath, .plusDeath⟩, ?_⟩
    rw [substituteIso_signedZigzag]
    exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  | _, _, _, _, @SignedCell.cuspDeath .minus .plus _ => by
    obtain ⟨π, hπ⟩ := exists_paragraph_turnedZigzagIso.1
    refine ⟨.comp π (.of ⟨.cuspMinusDeath, .minusDeath⟩), ?_⟩
    rw [substituteIso_signedZigzag]
    change _ = _ ≫ orientedReading.eval₂ π ≫ minusCuspIso.hom
    rw [hπ]
    exact (Category.comp_id _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (Iso.hom_inv_id_assoc _ _)).symm
  | _, _, _, _, @SignedCell.cuspBirth .plus .minus _ => by
    refine ⟨.of ⟨.cuspPlusBirth, .plusBirth⟩, ?_⟩
    rw [substituteIso_signedZigzag]
    change _ = 𝟙 _ ≫ pointCuspIso.inv ≫ _
    rw [Category.id_comp]
    rfl
  | _, _, _, _, @SignedCell.cuspBirth .minus .plus _ => by
    obtain ⟨π, hπ⟩ := exists_paragraph_turnedZigzagIso.2
    refine ⟨.comp (.of ⟨.cuspMinusBirth, .minusBirth⟩) π, ?_⟩
    rw [substituteIso_signedZigzag]
    change _ = 𝟙 _ ≫ minusCuspIso.inv ≫ orientedReading.eval₂ π
    rw [hπ, Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))).symm
  | _, _, _, _, @SignedCell.evUntwist .plus .minus _ => by
    refine ⟨.comp (.coh (Coherence.compAssoc (G := orientedCusps) (.braiding plusWord minusWord)
      (.braiding minusWord plusWord) Oriented.evSentence))
      (.comp (Paragraph.whiskerRight (G := orientedCusps)
        (.cohInv (Coherence.syllepsis (G := orientedCusps) plusWord minusWord)) Oriented.evSentence)
        (.coh (Coherence.idComp (G := orientedCusps) Oriented.evSentence))), ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.braiding (.of Point.plus) (.of Point.minus)) (.of (.ev (p := .minus) (q := .plus)
            nofun))) =
      whiskerLeftIso _ evTurn from refl_whiskerRight_trans _ _]
    exact (Category.comp_id _).trans ((comp_hom_eq turn_twice.1).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  | _, _, _, _, @SignedCell.evUntwist .minus .plus _ => by
    refine ⟨.id _, ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.braiding (.of Point.minus) (.of Point.plus)) (.of (.ev (p := .plus) (q := .minus)
            nofun))) =
      whiskerLeftIso _ (Iso.refl evHom) from refl_whiskerRight_trans _ _]
    exact evTurn.inv_hom_id.trans
      ((Category.comp_id _).trans (Bicategory.whiskerLeft_id _ _)).symm
  | _, _, _, _, @SignedCell.evTwist .plus .minus _ => by
    refine ⟨.comp (.cohInv (Coherence.idComp (G := orientedCusps) Oriented.evSentence))
      (.comp (Paragraph.whiskerRight (G := orientedCusps)
        (.coh (Coherence.syllepsis (G := orientedCusps) plusWord minusWord)) Oriented.evSentence)
        (.cohInv (Coherence.compAssoc (G := orientedCusps) (.braiding plusWord minusWord) (.braiding
            minusWord plusWord)
          Oriented.evSentence))), ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.braiding (.of Point.plus) (.of Point.minus)) (.of (.ev (p := .minus) (q := .plus)
            nofun))) =
      whiskerLeftIso _ evTurn from refl_whiskerRight_trans _ _]
    exact (congrArg Iso.hom turn_twice.1).trans (Category.id_comp _).symm
  | _, _, _, _, @SignedCell.evTwist .minus .plus _ => by
    refine ⟨.id _, ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.braiding (.of Point.minus) (.of Point.plus)) (.of (.ev (p := .plus) (q := .minus)
            nofun))) =
      whiskerLeftIso _ (Iso.refl evHom) from refl_whiskerRight_trans _ _]
    exact ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans rfl)
  | _, _, _, _, @SignedCell.coevUntwist .plus .minus _ => by
    refine ⟨.comp (.cohInv (Coherence.compAssoc (G := orientedCusps) Oriented.coevSentence
        (.braiding plusWord minusWord)
      (.braiding minusWord plusWord)))
      (.comp (Paragraph.whiskerLeft (G := orientedCusps) Oriented.coevSentence
        (.cohInv (Coherence.syllepsis (G := orientedCusps) plusWord minusWord))) (.coh
            (Coherence.compId (G := orientedCusps) Oriented.coevSentence))), ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.of (.coev (p := .minus) (q := .plus) nofun)) (.braiding (.of Point.minus) (.of
            Point.plus))) =
      whiskerRightIso coevTurn _ from trans_whiskerLeft_refl _ _]
    exact (Category.comp_id _).trans ((comp_hom_eq turn_twice.2).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  | _, _, _, _, @SignedCell.coevUntwist .minus .plus _ => by
    refine ⟨.id _, ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.of (.coev (p := .plus) (q := .minus) nofun)) (.braiding (.of Point.plus) (.of
            Point.minus))) =
      whiskerRightIso (Iso.refl coevHom) _ from trans_whiskerLeft_refl _ _]
    exact coevTurn.inv_hom_id.trans
      ((Category.comp_id _).trans (id_whiskerRight _ _)).symm
  | _, _, _, _, @SignedCell.coevTwist .plus .minus _ => by
    refine ⟨.comp (.cohInv (Coherence.compId (G := orientedCusps) Oriented.coevSentence))
      (.comp (Paragraph.whiskerLeft (G := orientedCusps) Oriented.coevSentence
        (.coh (Coherence.syllepsis (G := orientedCusps) plusWord minusWord)))
        (.coh (Coherence.compAssoc (G := orientedCusps) Oriented.coevSentence (.braiding
            plusWord minusWord)
          (.braiding minusWord plusWord)))), ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.of (.coev (p := .minus) (q := .plus) nofun)) (.braiding (.of Point.minus) (.of
            Point.plus))) =
      whiskerRightIso coevTurn _ from trans_whiskerLeft_refl _ _]
    exact (congrArg Iso.hom turn_twice.2).trans (Category.id_comp _).symm
  | _, _, _, _, @SignedCell.coevTwist .minus .plus _ => by
    refine ⟨.id _, ?_⟩

    rw [show substituteIso (hom' := readElbow) straightenElbow straightenElbowIso
        (.comp (.of (.coev (p := .plus) (q := .minus) nofun)) (.braiding (.of Point.plus) (.of
            Point.minus))) =
      whiskerRightIso (Iso.refl coevHom) _ from trans_whiskerLeft_refl _ _]
    exact ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans rfl)
  | _, _, _, _, @SignedCell.cuspDeath .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.cuspDeath .minus .minus h => absurd rfl h
  | _, _, _, _, @SignedCell.cuspBirth .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.cuspBirth .minus .minus h => absurd rfl h
  | _, _, _, _, @SignedCell.evUntwist .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.evUntwist .minus .minus h => absurd rfl h
  | _, _, _, _, @SignedCell.evTwist .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.evTwist .minus .minus h => absurd rfl h
  | _, _, _, _, @SignedCell.coevUntwist .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.coevUntwist .minus .minus h => absurd rfl h
  | _, _, _, _, @SignedCell.coevTwist .plus .plus h => absurd rfl h
  | _, _, _, _, @SignedCell.coevTwist .minus .minus h => absurd rfl h

/-- A signed pasting is conjugate to an oriented cusp pasting. -/
theorem exists_straighten {a b : Word Point} {f g : Sentence SignedElbow a b}
    (P : signedComputad.Paragraph f g) :
    ∃ π : orientedCusps.Paragraph
      (f.substitute straightenElbow) (g.substitute straightenElbow),
    forgetSigns.eval₂ P ≫
        (substituteIso (hom' := readElbow) straightenElbow straightenElbowIso g).hom =
      (substituteIso (hom' := readElbow) straightenElbow straightenElbowIso f).hom ≫
        orientedReading.eval₂ π :=
  exists_substitute straightenElbow straightenElbowIso (fun η => exists_straighten_cell η) P

end Canon.Bord2.Unoriented
