import Canon.Other.Proofs.Lemmas.Category.Monoidal.SingleLetterContexts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModelSentences
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented

/-!
# Sentences of the unoriented presentation up to cusps and symmetries

Up to isomorphisms pasted from coherence cells, cusps and symmetry cells, a sentence from a pair of
points to the unit is the evaluation times a closed sentence, a sentence from two pairs to the
unit removes them separately, crossed, or crossed after turning the second, times a closed
sentence, and a sentence out of the unit into a product with a pair factors through two inserted
pairs.

## Main definitions

* `Bord2.Unoriented.IsCuspOrTwist`, `Bord2.Unoriented.doubleCoevSentence`,
  `Bord2.Unoriented.separateSentence`, `Bord2.Unoriented.crossedSentence`,
  `Bord2.Unoriented.turnedSentence`.

## Main results

* `Bord2.Unoriented.exists_iso_ev`, `Bord2.Unoriented.exists_iso_pairs`,
  `Bord2.Unoriented.exists_iso_doubleCoev`, `Bord2.Unoriented.exists_isPastingIso_endoPow`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- The cusp and symmetry generators. -/
inductive IsCuspOrTwist : ∀ ⦃a b : Word Unit⦄ ⦃f g : Sentence Elbow a b⦄, Cell f g → Prop
  /-- The death of a zigzag. -/
  | cuspDeath : IsCuspOrTwist .cuspDeath
  /-- The birth of a zigzag. -/
  | cuspBirth : IsCuspOrTwist .cuspBirth
  /-- The evaluation is untwisted. -/
  | evUntwist : IsCuspOrTwist .evUntwist
  /-- The evaluation is twisted. -/
  | evTwist : IsCuspOrTwist .evTwist
  /-- The coevaluation is untwisted. -/
  | coevUntwist : IsCuspOrTwist .coevUntwist
  /-- The coevaluation is twisted. -/
  | coevTwist : IsCuspOrTwist .coevTwist

/-- The cusps and symmetry cells as a class of generators of the presentation. -/
abbrev twists : GeneratorClass presentation := IsCuspOrTwist

/-- The presentation on the coherence cells, cusps and symmetry cells alone. -/
abbrev twistPresentation : SymmetricMonoidalPresentation.{0} := restrict twists

/-- The bicategory of sentences and pastings of coherence cells, cusps and symmetry cells. -/
abbrev TwistFree : Type := twistPresentation.Free

/-- The point of the presentation. -/
abbrev point : presentation.Free := ⟨ptWord⟩

/-- The pair of points of the presentation. -/
abbrev pair : presentation.Free := ⟨.tensor ptWord ptWord⟩

/-- The evaluation of the presentation. -/
abbrev evHom : pair ⟶ unit := Free.ofHom (P := presentation) Elbow.ev

/-- The coevaluation of the presentation. -/
abbrev coevHom : (unit : presentation.Free) ⟶ pair := Free.ofHom (P := presentation) Elbow.coev

/-- The zigzag, invertible by cusps. -/
def zigzagCuspIso : (Sentence.eval (fun x => Free.mk (P := twistPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagSentence) ≅
      𝟙 (Free.mk (P := twistPresentation) ptWord) where
  hom := Free.ofHom₂ (P := twistPresentation) ⟨Cell.cuspDeath, .cuspDeath⟩
  inv := Free.ofHom₂ (P := twistPresentation) ⟨Cell.cuspBirth, .cuspBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversion)
  inv_hom_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversion')

/-- The twisted evaluation, isomorphic to the evaluation by symmetry cells. -/
def evTwistIso : (Sentence.eval (fun x => Free.mk (P := twistPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) (.comp (.braiding ptWord ptWord) evSentence)) ≅
      Sentence.eval (fun x => Free.mk (P := twistPresentation) (.of x))
        (fun g => ClassWords.homCast (Sentence.of g)) evSentence where
  hom := Free.ofHom₂ (P := twistPresentation) ⟨Cell.evUntwist, .evUntwist⟩
  inv := Free.ofHom₂ (P := twistPresentation) ⟨Cell.evTwist, .evTwist⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.evUntwistTwist)
  inv_hom_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.evTwistUntwist)

/-- The twisted coevaluation, isomorphic to the coevaluation by symmetry cells. -/
def coevTwistIso : (Sentence.eval (fun x => Free.mk (P := twistPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) (.comp coevSentence (.braiding ptWord ptWord))) ≅
      Sentence.eval (fun x => Free.mk (P := twistPresentation) (.of x))
        (fun g => ClassWords.homCast (Sentence.of g)) coevSentence where
  hom := Free.ofHom₂ (P := twistPresentation) ⟨Cell.coevUntwist, .coevUntwist⟩
  inv := Free.ofHom₂ (P := twistPresentation) ⟨Cell.coevTwist, .coevTwist⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.coevUntwistTwist)
  inv_hom_id := Free.cellMk_eq_of_rel (P := twistPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.coevTwistUntwist)

/-- The letter in the category of classes. -/
abbrev letter : ClassCategory TwistFree :=
  letterClass (Free.universalModel (P := twistPresentation)).obj ()

/-- The class of the evaluation. -/
abbrev evClass : MonoidalCategoryStruct.tensorObj letter letter ⟶
    MonoidalCategoryStruct.tensorUnit (ClassCategory TwistFree) :=
  classOf twists evHom

/-- The class of the coevaluation. -/
abbrev coevClass : MonoidalCategoryStruct.tensorUnit (ClassCategory TwistFree) ⟶
    MonoidalCategoryStruct.tensorObj letter letter :=
  classOf twists coevHom

/-- Turning does not change the classes of the elbows. -/
theorem turn_classes :
    (BraidedCategory.braiding letter letter).hom ≫ evClass = evClass ∧
      coevClass ≫ (BraidedCategory.braiding letter letter).hom = coevClass :=
  ⟨cls_eq evTwistIso, cls_eq coevTwistIso⟩

/-- The elbows satisfy the zigzag equations on classes. -/
theorem isZigzag_classes : MonoidalElbows.IsZigzag evClass coevClass :=
  isZigzag_cls_of_symmetric (B := TwistFree) evTwistIso coevTwistIso zigzagCuspIso

/-- Every sentence is layered. -/
theorem isLayered_twistFree {v w : Word Unit} (f : Sentence Elbow v w) :
    IsLayered (Free.universalModel (P := twistPresentation)).obj (a := ()) (b := ())
      evClass coevClass (cls ((Free.universalModel (P := twistPresentation)).evalHom f)) :=
  isLayered_evalHom (Free.universalModel (P := twistPresentation)).toInterpretation
    ((Free.universalModel (P := twistPresentation)).hom Elbow.ev)
    ((Free.universalModel (P := twistPresentation)).hom Elbow.coev)
    (fun g => match g with
      | .ev => isLayered_elbows.1
      | .coev => isLayered_elbows.2) f

/-- A sentence has the class of its value. -/
theorem classOf_eq_evalHom {v w : Word Unit} (f : Sentence Elbow v w) :
    HEq (cls ((Free.universalModel (P := twistPresentation)).evalHom f))
      (cls (B := TwistFree) (a := Free.mk v) (b := Free.mk w) f) := by
  have key : ∀ {a a' b b' : TwistFree} {x : a ⟶ b} {y : a' ⟶ b'}, a = a' → b = b' → HEq x y →
      HEq (cls x) (cls y) := by
    intro a a' b b' x y ha hb hxy
    subst ha hb; cases hxy; rfl
  exact (key (ClassWords.eval_word (P := twistPresentation) v)
    (ClassWords.eval_word (P := twistPresentation) w)
      (ClassWords.eval_sentence (P := twistPresentation) f)).trans
    (heq_of_eq (cls_eq (normaliseIso (P := twistPresentation) f)))

/-- The two inserted pairs, as a sentence. -/
abbrev doubleCoevSentence : (unit : presentation.Free) ⟶ tensorObj pair pair :=
  coevHom ≫
    (tensorHom ((SymmetricMonoidalBicategoryData.rightUnitor point).hom ≫
        tensorHom (𝟙 point) coevHom ≫
        (SymmetricMonoidalBicategoryData.associator _ _ _).inv) (𝟙 point) ≫
      (SymmetricMonoidalBicategoryData.associator _ _ _).hom)

/-- The two pairs removed separately, as a sentence. -/
abbrev separateSentence : tensorObj pair pair ⟶ unit :=
  tensorHom evHom evHom ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom

/-- The inner points removed and then the outer, as a sentence. -/
abbrev crossedSentence : tensorObj pair pair ⟶ unit :=
  (SymmetricMonoidalBicategoryData.associator pair point point).inv ≫
    tensorHom (ElbowCells.foldRight (b := point) evHom) (𝟙 point) ≫ evHom

/-- The second pair turned, and both then removed crossed, as a sentence. -/
abbrev turnedSentence : tensorObj pair pair ⟶ unit :=
  tensorHom (𝟙 pair) (braiding point point) ≫ crossedSentence

/-- The class of the inserted pairs. -/
theorem classOf_doubleCoev :
    classOf twists doubleCoevSentence = MonoidalElbows.doubleCoev coevClass := by
  rw [MonoidalElbows.doubleCoev, turn_classes.2]
  rfl

/-- The power of the circle has the class of the power. -/
theorem classOf_endoPow (n : ℕ) :
    classOf twists (endoPow (coevHom ≫ evHom) n) = End.of (coevClass ≫ evClass) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', End.mul_def, ← ih]
    rfl

/-- The turning hypothesis of closed composites. -/
theorem heq_turn : () = () → HEq (coevClass ≫ (BraidedCategory.braiding letter letter).hom)
    coevClass :=
  fun _ => heq_of_eq turn_classes.2

/-- Each closed sentence is a power of the circle by coherence cells, cusps and symmetry cells. -/
theorem exists_isPastingIso_endoPow (z : (unit : presentation.Free) ⟶ unit) :
    ∃ (n : ℕ) (i : z ≅ endoPow (coevHom ≫ evHom) n), IsPastingIso twists i := by
  obtain ⟨n, hn⟩ := (isLayered_twistFree (v := .unit) (w := .unit) z []).exists_eq_pow
    isZigzag_classes heq_turn
  have hz := eq_of_heq (classOf_eq_evalHom (v := .unit) (w := .unit) z)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls
    (f := z) (g := endoPow (coevHom ≫ evHom) n) (p := twists) (by
      rw [classOf_endoPow, ← hn]
      exact hz.symm.trans (unit_conj (C := ClassCategory TwistFree) _).symm)
  exact ⟨n, i, hi⟩

/-- A sentence from a pair to the unit is the evaluation times a closed sentence. -/
theorem exists_iso_ev (q : pair ⟶ (unit : presentation.Free)) :
    ∃ (z : (unit : presentation.Free) ⟶ unit) (i : q ≅ evHom ≫ z), IsPastingIso twists i := by
  obtain ⟨n, hn⟩ := ((isLayered_twistFree (v := .tensor ptWord ptWord) (w := .unit) q []).isMatching
    isZigzag_classes heq_turn .nil).eq_two_letter turn_classes.1
  have hq := eq_of_heq (classOf_eq_evalHom (v := .tensor ptWord ptWord) (w := .unit) q)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls
    (f := q) (g := evHom ≫ endoPow (coevHom ≫ evHom) n) (p := twists) (by
      change classOf twists q = evClass ≫ classOf twists (endoPow (coevHom ≫ evHom) n)
      rw [classOf_endoPow]
      exact hq.symm.trans
        (MonoidalElbows.eq_evaluation_of_chart (C := ClassCategory TwistFree) _ evClass _ hn))
  exact ⟨_, i, hi⟩

/-- A sentence from two pairs to the unit removes them separately, crossed, or crossed after
turning the second, times a closed sentence. -/
theorem exists_iso_pairs (q : tensorObj pair pair ⟶ (unit : presentation.Free)) :
    ∃ z : (unit : presentation.Free) ⟶ unit,
      (∃ i : q ≅ separateSentence ≫ z, IsPastingIso twists i) ∨
      (∃ i : q ≅ crossedSentence ≫ z, IsPastingIso twists i) ∨
        ∃ i : q ≅ turnedSentence ≫ z, IsPastingIso twists i := by
  obtain ⟨n, hn⟩ := ((isLayered_twistFree
    (v := .tensor (.tensor ptWord ptWord) (.tensor ptWord ptWord)) (w := .unit) q
      []).isMatching isZigzag_classes heq_turn .nil).eq_four_letter turn_classes.1
  have hq := eq_of_heq (classOf_eq_evalHom
    (v := .tensor (.tensor ptWord ptWord) (.tensor ptWord ptWord)) (w := .unit) q)
  refine ⟨endoPow (coevHom ≫ evHom) n, hn.imp (fun hn => ?_)
    (Or.imp (fun hn => ?_) fun hn => ?_)⟩
  · refine exists_isPastingIso_of_cls ?_
    change classOf twists q = classOf twists separateSentence ≫ classOf twists (endoPow _ n)
    rw [classOf_endoPow]
    exact hq.symm.trans
      (MonoidalElbows.eq_separate_of_chart (C := ClassCategory TwistFree) _ evClass _ hn)
  · refine exists_isPastingIso_of_cls ?_
    change classOf twists q = classOf twists crossedSentence ≫ classOf twists (endoPow _ n)
    rw [classOf_endoPow]
    exact hq.symm.trans
      (MonoidalElbows.eq_crossedLetter_of_chart (C := ClassCategory TwistFree) _ evClass _ hn)
  · refine exists_isPastingIso_of_cls ?_
    change classOf twists q = classOf twists turnedSentence ≫ classOf twists (endoPow _ n)
    rw [classOf_endoPow]
    exact hq.symm.trans
      (MonoidalElbows.eq_turned_of_chart (C := ClassCategory TwistFree) _ evClass _ hn)

/-- A sentence out of the unit into a product with a pair factors through two inserted pairs. -/
theorem exists_iso_doubleCoev {w : presentation.Free} (h : unit ⟶ tensorObj pair w) :
    ∃ (m : pair ⟶ w) (i : h ≅ doubleCoevSentence ≫ tensorHom (𝟙 pair) m),
      IsPastingIso twists i := by
  obtain ⟨m, hm⟩ := isZigzag_classes.exists_eq_doubleCoev
    (W := (⟨Free.mk w.word⟩ : ClassCategory TwistFree)) (classOf twists h)
  rw [← classOf_doubleCoev] at hm
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists) (f := h)
    (g := doubleCoevSentence ≫ tensorHom (𝟙 pair) m) hm
  exact ⟨m, i, hi⟩

end Canon.Bord2.Unoriented
