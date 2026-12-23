import Canon.Other.Proofs.Lemmas.Category.Monoidal.PairContexts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModelSentences
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented

/-!
# Sentences of the oriented presentation up to cusps

Up to isomorphisms pasted from coherence cells and cusps, a sentence from a pair of points to the
unit is the evaluation times a closed sentence, a sentence from two pairs to the unit removes
them separately or crossed, times a closed sentence, and a sentence out of the unit into a
product with a pair factors through two inserted pairs.

## Main definitions

* `Bord2.Oriented.IsCusp`, `Bord2.Oriented.doubleCoevSentence`, `Bord2.Oriented.separateSentence`,
  `Bord2.Oriented.crossedSentence`.

## Main results

* `Bord2.Oriented.exists_iso_ev`, `Bord2.Oriented.exists_iso_pairs`,
  `Bord2.Oriented.exists_iso_doubleCoev`, `Bord2.Oriented.exists_isPastingIso_endoPow`.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- The cusp generators. -/
inductive IsCusp : ∀ ⦃a b : Word Point⦄ ⦃f g : Sentence Elbow a b⦄, Cell f g → Prop
  /-- The death of a zigzag of the positive point. -/
  | plusDeath : IsCusp .cuspPlusDeath
  /-- The birth of a zigzag of the positive point. -/
  | plusBirth : IsCusp .cuspPlusBirth
  /-- The death of a zigzag of the negative point. -/
  | minusDeath : IsCusp .cuspMinusDeath
  /-- The birth of a zigzag of the negative point. -/
  | minusBirth : IsCusp .cuspMinusBirth

/-- The cusps as a class of generators of the presentation. -/
abbrev cusps : GeneratorClass presentation := IsCusp

/-- The presentation on the coherence cells and cusps alone. -/
abbrev cuspPresentation : SymmetricMonoidalPresentation.{0} := restrict cusps

/-- The bicategory of sentences and pastings of coherence cells and cusps. -/
abbrev CuspFree : Type := cuspPresentation.Free

/-- The pair of points of the presentation. -/
abbrev pair : presentation.Free := ⟨.tensor plusWord minusWord⟩

/-- The positive point of the presentation. -/
abbrev posPt : presentation.Free := ⟨plusWord⟩

/-- The negative point of the presentation. -/
abbrev negPt : presentation.Free := ⟨minusWord⟩

/-- The evaluation of the presentation. -/
abbrev evHom : pair ⟶ unit := Free.ofHom (P := presentation) Elbow.ev

/-- The coevaluation of the presentation. -/
abbrev coevHom : (unit : presentation.Free) ⟶ pair := Free.ofHom (P := presentation) Elbow.coev

/-- The zigzag of the positive point, invertible by cusps. -/
def cuspPlusIso : (Sentence.eval (fun x => Free.mk (P := cuspPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagPlus) ≅
      𝟙 (Free.mk (P := cuspPresentation) plusWord) where
  hom := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspPlusDeath, .plusDeath⟩
  inv := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspPlusBirth, .plusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversionPlus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversionPlus')

/-- The zigzag of the negative point, invertible by cusps. -/
def cuspMinusIso : (Sentence.eval (fun x => Free.mk (P := cuspPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagMinus) ≅
      𝟙 (Free.mk (P := cuspPresentation) minusWord) where
  hom := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspMinusDeath, .minusDeath⟩
  inv := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspMinusBirth, .minusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversionMinus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := presentation) Relation.cuspInversionMinus')

/-- The letters in the category of classes of the cusp bicategory. -/
abbrev letters : Point → ClassCategory CuspFree :=
  letterClass (Free.universalModel (P := cuspPresentation)).obj

/-- The class of the evaluation. -/
abbrev evClass : MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus) ⟶
    MonoidalCategoryStruct.tensorUnit (ClassCategory CuspFree) :=
  classOf cusps evHom

/-- The class of the coevaluation. -/
abbrev coevClass : MonoidalCategoryStruct.tensorUnit (ClassCategory CuspFree) ⟶
    MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus) :=
  classOf cusps coevHom

/-- The elbows satisfy the zigzag equations on classes. -/
theorem isZigzag_classes : MonoidalElbows.IsZigzag evClass coevClass :=
  isZigzag_cls (B := CuspFree) ⟨cuspPlusIso⟩ ⟨cuspMinusIso⟩

/-- Every sentence is layered. -/
theorem isLayered_cuspFree {v w : Word Point} (f : Sentence Elbow v w) :
    IsLayered (Free.universalModel (P := cuspPresentation)).obj (a := Point.plus)
      (b := Point.minus) evClass coevClass
      (cls ((Free.universalModel (P := cuspPresentation)).evalHom f)) :=
  isLayered_evalHom (Free.universalModel (P := cuspPresentation)).toInterpretation
    ((Free.universalModel (P := cuspPresentation)).hom Elbow.ev)
    ((Free.universalModel (P := cuspPresentation)).hom Elbow.coev)
    (fun g => match g with
      | .ev => isLayered_elbows.1
      | .coev => isLayered_elbows.2) f

/-- A sentence with one pair or none at its ends has the class of its value. -/
theorem classOf_eq_evalHom {v w : Word Point} (f : Sentence Elbow v w) :
    HEq (cls ((Free.universalModel (P := cuspPresentation)).evalHom f))
      (cls (B := CuspFree) (a := Free.mk v) (b := Free.mk w) f) := by
  have key : ∀ {a a' b b' : CuspFree} {x : a ⟶ b} {y : a' ⟶ b'}, a = a' → b = b' → HEq x y →
      HEq (cls x) (cls y) := by
    intro a a' b b' x y ha hb hxy
    subst ha hb; cases hxy; rfl
  exact (key (ClassWords.eval_word (P := cuspPresentation) v)
    (ClassWords.eval_word (P := cuspPresentation) w)
      (ClassWords.eval_sentence (P := cuspPresentation) f)).trans
    (heq_of_eq (cls_eq (normaliseIso (P := cuspPresentation) f)))

/-- The two inserted pairs, as a sentence. -/
abbrev doubleCoevSentence : (unit : presentation.Free) ⟶ tensorObj pair pair :=
  coevHom ≫
    (tensorHom ((SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        tensorHom (𝟙 posPt)
          (coevHom ≫ braiding posPt negPt) ≫
        (SymmetricMonoidalBicategoryData.associator _ _ _).inv) (𝟙 negPt) ≫
      (SymmetricMonoidalBicategoryData.associator _ _ _).hom)

/-- The two pairs removed separately, as a sentence. -/
abbrev separateSentence : tensorObj pair pair ⟶ unit :=
  tensorHom evHom evHom ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom

/-- The inner letters removed turned and then the outer, as a sentence. -/
abbrev crossedSentence : tensorObj pair pair ⟶ unit :=
  (SymmetricMonoidalBicategoryData.associator pair posPt negPt).inv ≫
    tensorHom (ElbowCells.foldRight (b := negPt)
      (braiding negPt posPt ≫ evHom)) (𝟙 negPt) ≫ evHom

/-- The power of the circle has the class of the power. -/
theorem classOf_endoPow (n : ℕ) :
    classOf cusps (endoPow (coevHom ≫ evHom) n) = End.of (coevClass ≫ evClass) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', End.mul_def, ← ih]
    rfl

/-- Each closed sentence is a power of the circle by coherence cells and cusps. -/
theorem exists_isPastingIso_endoPow (z : (unit : presentation.Free) ⟶ unit) :
    ∃ (n : ℕ) (i : z ≅ endoPow (coevHom ≫ evHom) n), IsPastingIso cusps i := by
  obtain ⟨n, hn⟩ := (isLayered_cuspFree (v := .unit) (w := .unit) z []).exists_eq_pow
    isZigzag_classes nofun
  have hz := eq_of_heq (classOf_eq_evalHom (v := .unit) (w := .unit) z)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls
    (f := z) (g := endoPow (coevHom ≫ evHom) n) (p := cusps) (by
      rw [classOf_endoPow, ← hn]
      exact hz.symm.trans (unit_conj (C := ClassCategory CuspFree) _).symm)
  exact ⟨n, i, hi⟩

/-- A sentence from a pair to the unit is the evaluation times a closed sentence. -/
theorem exists_iso_ev (q : pair ⟶ (unit : presentation.Free)) :
    ∃ (z : (unit : presentation.Free) ⟶ unit) (i : q ≅ evHom ≫ z), IsPastingIso cusps i := by
  obtain ⟨n, hn⟩ := ((isLayered_cuspFree (v := .tensor plusWord minusWord) (w := .unit) q
      []).isMatching
    isZigzag_classes nofun .nil).eq_two (nofun : Point.plus ≠ Point.minus)
  have hq := eq_of_heq (classOf_eq_evalHom (v := .tensor plusWord minusWord) (w := .unit) q)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls
    (f := q) (g := evHom ≫ endoPow (coevHom ≫ evHom) n) (p := cusps) (by
      change classOf cusps q = evClass ≫ classOf cusps (endoPow (coevHom ≫ evHom) n)
      rw [classOf_endoPow]
      exact hq.symm.trans (MonoidalElbows.eq_evaluation_of_chart (C := ClassCategory CuspFree) _
          evClass _ hn))
  exact ⟨_, i, hi⟩

/-- A sentence from two pairs to the unit removes them separately or crossed, times a closed
sentence. -/
theorem exists_iso_pairs (q : tensorObj pair pair ⟶ (unit : presentation.Free)) :
    ∃ z : (unit : presentation.Free) ⟶ unit,
      (∃ i : q ≅ separateSentence ≫ z, IsPastingIso cusps i) ∨
        ∃ i : q ≅ crossedSentence ≫ z, IsPastingIso cusps i := by
  obtain ⟨n, hn⟩ := ((isLayered_cuspFree
    (v := .tensor (.tensor plusWord minusWord) (.tensor plusWord minusWord)) (w := .unit) q
      []).isMatching isZigzag_classes nofun .nil).eq_four (nofun : Point.plus ≠ Point.minus)
  have hq := eq_of_heq (classOf_eq_evalHom
    (v := .tensor (.tensor plusWord minusWord) (.tensor plusWord minusWord)) (w := .unit) q)
  refine ⟨endoPow (coevHom ≫ evHom) n, hn.imp (fun hn => ?_) (fun hn => ?_)⟩
  · refine exists_isPastingIso_of_cls ?_
    change classOf cusps q = classOf cusps separateSentence ≫ classOf cusps (endoPow _ n)
    rw [classOf_endoPow]
    exact hq.symm.trans (MonoidalElbows.eq_separate_of_chart (C := ClassCategory CuspFree) _
        evClass _ hn)
  · refine exists_isPastingIso_of_cls ?_
    change classOf cusps q = classOf cusps crossedSentence ≫ classOf cusps (endoPow _ n)
    rw [classOf_endoPow]
    exact hq.symm.trans (MonoidalElbows.eq_crossed_of_chart (C := ClassCategory CuspFree) _
        evClass _ hn)

/-- A sentence out of the unit into a product with a pair factors through two inserted pairs. -/
theorem exists_iso_doubleCoev {w : presentation.Free} (h : unit ⟶ tensorObj pair w) :
    ∃ (m : pair ⟶ w) (i : h ≅ doubleCoevSentence ≫ tensorHom (𝟙 pair) m),
      IsPastingIso cusps i := by
  have H := isZigzag_classes.exists_eq_doubleCoev (W := (⟨Free.mk w.word⟩ : ClassCategory CuspFree))
    (classOf cusps h)
  obtain ⟨m, hm⟩ := H
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := cusps) (f := h)
    (g := doubleCoevSentence ≫ tensorHom (𝟙 pair) m) hm
  exact ⟨m, i, hi⟩

end Canon.Bord2.Oriented
