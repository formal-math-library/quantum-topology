/-
The vectors of sentences in a homomorphism are those of its model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer
import Canon.Lemmas.StatementNotions.Functional.Transformation
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ParagraphCells
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.WordExterior
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.WordTransport

/-!
# The vectors of a homomorphism and of its model

A symmetric monoidal homomorphism `Z` to linear categories, restricted to a presentation along a
model `φ₀`, is equivalent to the homomorphism of a model `φ`.  Then the vectors of sentences in `Z`
correspond to those in `φ`, compatibly with paragraphs, gluing, unions and the structure symbols.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.wordTransport`: the comparison at words.
* `ShortProofs.TuraevViroExtended.Pieces.exists_sentenceVectors`: that of the vectors.
-/

open CategoryTheory Bicategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open StatementNotions.Functional (linear image cell pointComp ext extHom extMap extAssoc extBraid
  extUnit unitIso generator component transMap transExt transOne tensorFunctor)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₂ v₂ u₂ w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {B : SymMonBicat.{w₂, v₂, u₂}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat}
  {P : SymmetricMonoidalPresentation.{u}} {φ₀ : P.Model B} {φ : P.Model V.toSymMonBicat}
  (θ : SymmetricMonoidalTransformation (WordCells.imageHom Z φ₀) (WordCells.hom φ))

/-- The functor at a word. -/
def wordFunctor (a : FreeMonoidalCategory P.gen₀) :
    (linear Z).obj (φ₀.word a) ⟶ wordCat V (letterCat φ) a :=
  component θ a

/-- The comparison along a sentence. -/
abbrev wordMove {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (x : (linear Z).obj (φ₀.word a)) :
    (wordFunctor θ b).functor.obj ((image (linear Z) (φ₀.sentence s)).functor.obj x) ≅
      (sentenceCat φ s).functor.obj ((wordFunctor θ a).functor.obj x) :=
  transMap θ (a := a) (a' := b) s x

/-- The comparison of an exterior product. -/
def wordPure {a b : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) : (wordFunctor θ (a.tensor b)).functor.obj (ext Z x y) ≅
      V.box.pure ((wordFunctor θ a).functor.obj x) ((wordFunctor θ b).functor.obj y) :=
  (wordFunctor θ (a.tensor b)).functor.mapIso (WordCells.extIso Z φ₀ x y).symm ≪≫
    transExt θ (a := a) (b := b) x y

/-- The comparison of the generator. -/
def wordOne : (wordFunctor θ .unit).functor.obj (generator Z) ≅ V.unitObj :=
  (wordFunctor θ .unit).functor.mapIso (unitIso Z (generator Z)).symm ≪≫ transOne θ

/-- The comparison along sentences is compatible with paragraphs. -/
theorem wordMove_cell {a b : FreeMonoidalCategory P.gen₀} {s s' : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ s s') (x : (linear Z).obj (φ₀.word a)) :
    (wordFunctor θ b).functor.map (cell (linear Z) x (φ₀.paragraph p)) ≫ (wordMove θ s' x).hom =
      (wordMove θ s x).hom ≫ NatTrans.app
        (show sentenceCat φ s ⟶ sentenceCat φ s' from φ.paragraph p)
          ((wordFunctor θ a).functor.obj x) := by
  rw [← WordCells.map₂_paragraphCell φ₀ p, ← WordCells.map₂_paragraphCell φ p]
  exact StatementNotions.Functional.transMap_cell θ (a := a) (a' := b) (h := s) (h' := s')
    (WordCells.paragraphCell p) x

/-- The comparison along a composite. -/
theorem wordMove_comp {a b c : FreeMonoidalCategory P.gen₀} (t : BinarySentence P.gen₁ b c)
    (s : BinarySentence P.gen₁ a b) (x : (linear Z).obj (φ₀.word a)) :
    (wordFunctor θ c).functor.map (pointComp (linear Z) x (φ₀.sentence s) (φ₀.sentence t)).hom ≫
        (wordMove θ t _).hom ≫ (sentenceCat φ t).functor.map (wordMove θ s x).hom =
      (wordMove θ (t.comp s) x).hom := by
  have h := StatementNotions.Functional.transMap_comp θ (a := a) (b := b) (c := c) s t x
  have h₁ : (pointComp (linear (WordCells.imageHom Z φ₀)) x s t).hom =
      (pointComp (linear Z) x (φ₀.sentence s) (φ₀.sentence t)).hom :=
    (congrArg (· ≫ _) (StatementNotions.Functional.cell_id (linear Z) x
      (φ₀.sentence s ≫ φ₀.sentence t))).trans (Category.id_comp _)
  have h₂ : (pointComp (linear (WordCells.hom φ)) ((wordFunctor θ a).functor.obj x) s t).hom =
      𝟙 _ := rfl
  refine (congrArg (fun f => (wordFunctor θ c).functor.map f ≫ _) h₁.symm).trans (h.trans ?_)
  exact (congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)

/-- The comparison along an identity. -/
theorem wordMove_id (a : FreeMonoidalCategory P.gen₀) (x : (linear Z).obj (φ₀.word a)) :
    (wordFunctor θ a).functor.map (unitIso Z x).hom =
      (wordMove θ (.word (.sym (.id a))) x).hom := by
  have h := StatementNotions.Functional.transMap_id θ (a := a) x
  have h₁ : (unitIso (WordCells.imageHom Z φ₀) (a := a) x).hom = (unitIso Z x).hom :=
    (congrArg (· ≫ _) (StatementNotions.Functional.cell_id (linear Z) x (𝟙 (φ₀.word a)))).trans
      (Category.id_comp _)
  have h₂ : (unitIso (WordCells.hom φ) (a := a) ((wordFunctor θ a).functor.obj x)).hom = 𝟙 _ := rfl
  refine (congrArg (fun f => (wordFunctor θ a).functor.map f) h₁.symm).trans (h.trans ?_)
  exact (congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)

/-- The comparison of exterior products is natural. -/
theorem map_wordPure {a b : FreeMonoidalCategory P.gen₀} {x x' : (linear Z).obj (φ₀.word a)}
    {y y' : (linear Z).obj (φ₀.word b)} (f : x ⟶ x') (g : y ⟶ y') :
    (wordFunctor θ (a.tensor b)).functor.map (extHom Z f g) ≫ (wordPure θ x' y').hom =
      (wordPure θ x y).hom ≫
        V.box.pureHom ((wordFunctor θ a).functor.map f) ((wordFunctor θ b).functor.map g) :=
  let i : image (linear Z) (𝟙 (φ₀.word (a.tensor b))) ⟶ 𝟙 _ := (Z.mapId _).hom
  conj_chase (wordFunctor θ (a.tensor b)).functor (WordCells.extIso Z φ₀ x y)
    (WordCells.extIso Z φ₀ x' y') (extHom (WordCells.imageHom Z φ₀) (a := a) (b := b) f g)
    (NatTrans.naturality i (extHom Z f g))
    (StatementNotions.Functional.map_transExt θ (a := a) (b := b) f g)

/-- The comparison of exterior products along a union of sentences. -/
theorem wordPure_union {a b a' b' : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (t : BinarySentence P.gen₁ a' b') (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word a')) :
    (wordFunctor θ (b.tensor b')).functor.map
          (extMap Z (φ₀.sentence s) (φ₀.sentence t) x y).hom ≫
        (wordPure θ _ _).hom ≫ V.box.pureHom (wordMove θ s x).hom (wordMove θ t y).hom =
      (wordMove θ (s.tensor t) (ext Z x y)).hom ≫
        (sentenceCat φ (s.tensor t)).functor.map (wordPure θ x y).hom ≫
          (V.box.mapPure (sentenceCat φ s) (sentenceCat φ t) _ _).hom := by
  have h := (StatementNotions.Functional.transExt_extMap θ (a := a) (a' := b) (b := a') (b' := b')
    s t x y).trans (congrArg (fun f => _ ≫ _ ≫ Iso.hom f) (WordCells.extMap_hom φ (a := a)
      (a' := b) (b := a') (b' := b') ((wordFunctor θ a).functor.obj x)
        ((wordFunctor θ a').functor.obj y) s t))
  let n : image (linear Z) (φ₀.sentence (s.tensor t)) ≫ wordFunctor θ (b.tensor b') ≅
      wordFunctor θ (a.tensor a') ≫ sentenceCat φ (s.tensor t) :=
    θ.naturality (a := a.tensor a') (b := b.tensor b') (s.tensor t)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (shift_chase (wordFunctor θ (b.tensor b')).functor (wordFunctor θ (a.tensor a')).functor
      (image (linear Z) (φ₀.sentence (s.tensor t))).functor (sentenceCat φ (s.tensor t)).functor
      n.hom (WordCells.extIso Z φ₀ x y) (WordCells.extIso Z φ₀ (a := b) (b := b') _ _)
      (WordCells.extMap_comp Z φ₀ (a := a) (a' := b) (b := a') (b' := b') x y s t) h)

/-- The comparison of exterior products along an exchange. -/
theorem wordPure_braid {a b : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) :
    (wordFunctor θ (b.tensor a)).functor.map (extBraid Z x y).hom ≫ (wordPure θ y x).hom =
      (wordMove θ (.word (.sym (.braid a b))) (ext Z x y)).hom ≫
        (V.symmetric.braiding.bApp _ _).functor.map (wordPure θ x y).hom ≫
          (V.braidPure _ _).hom := by
  have h := (StatementNotions.Functional.transExt_extBraid θ (a := a) (b := b) x y).trans
    (congrArg (fun f => _ ≫ _ ≫ Iso.hom f) (WordCells.extBraid_hom φ (a := a) (b := b)
      ((wordFunctor θ a).functor.obj x) ((wordFunctor θ b).functor.obj y)))
  let s : BinarySentence P.gen₁ (a.tensor b) (b.tensor a) := .word (.sym (.braid a b))
  let n : image (linear Z) (φ₀.sentence s) ≫ wordFunctor θ (b.tensor a) ≅
      wordFunctor θ (a.tensor b) ≫ sentenceCat φ s :=
    θ.naturality (a := a.tensor b) (b := b.tensor a) s
  exact shift_chase (wordFunctor θ (b.tensor a)).functor (wordFunctor θ (a.tensor b)).functor
      (image (linear Z) (φ₀.sentence s)).functor (sentenceCat φ s).functor
      n.hom (WordCells.extIso Z φ₀ x y) (WordCells.extIso Z φ₀ y x)
      (WordCells.extBraid_comp Z φ₀ (a := a) (b := b) x y) h

/-- The comparison of exterior products along an associator. -/
theorem wordPure_assoc {a b c : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) (z : (linear Z).obj (φ₀.word c)) :
    (wordFunctor θ (a.tensor (b.tensor c))).functor.map (extAssoc Z x y z).hom ≫
        (wordPure θ (b := b.tensor c) x (ext Z y z)).hom ≫
          (V.pureIso (Iso.refl _) (wordPure θ y z)).hom =
      (wordMove θ (.word (.sym (.assoc a b c))) (ext Z (ext Z x y) z)).hom ≫
        (V.monoidal.assocApp _ _ _).functor.map
          ((wordPure θ (a := a.tensor b) (ext Z x y) z).hom ≫
            (V.pureIso (wordPure θ x y) (Iso.refl _)).hom) ≫ (V.assocPure _ _ _).hom := by
  have h := (StatementNotions.Functional.transExt_extAssoc θ (a := a) (b := b) (c := c) x y z).trans
    (congrArg (fun f => _ ≫ _ ≫ Iso.hom f) (WordCells.extAssoc_hom φ (a := a) (b := b) (c := c)
      ((wordFunctor θ a).functor.obj x) ((wordFunctor θ b).functor.obj y)
        ((wordFunctor θ c).functor.obj z)))
  let s : BinarySentence P.gen₁ ((a.tensor b).tensor c) (a.tensor (b.tensor c)) :=
    .word (.sym (.assoc a b c))
  let n : image (linear Z) (φ₀.sentence s) ≫ wordFunctor θ (a.tensor (b.tensor c)) ≅
      wordFunctor θ ((a.tensor b).tensor c) ≫ sentenceCat φ s :=
    θ.naturality (a := (a.tensor b).tensor c) (b := a.tensor (b.tensor c)) s
  have h₁ := shift_chase (wordFunctor θ (a.tensor (b.tensor c))).functor
    (wordFunctor θ ((a.tensor b).tensor c)).functor (image (linear Z) (φ₀.sentence s)).functor
    (sentenceCat φ s).functor n.hom _ _
    (WordCells.extAssoc_comp Z φ₀ (a := a) (b := b) (c := c) x y z) h
  refine (congrArg (_ ≫ ·) (pair_chase V _ _ _ (map_wordPure θ (a := a) (b := b.tensor c) (𝟙 x)
    (WordCells.extIso Z φ₀ y z).inv) ?_ ?_)).trans (h₁.trans
      (congrArg (fun f => _ ≫ (sentenceCat φ s).functor.map f ≫ _) (pair_chase V _ _ _
        (map_wordPure θ (a := a.tensor b) (b := c) (WordCells.extIso Z φ₀ x y).inv (𝟙 z))
          ?_ ?_).symm))
  · exact (Category.comp_id (X := (component θ (a : P.freeQuotient.carrier)).functor.obj x) _).trans
      (CategoryTheory.Functor.map_id _ x)
  · rfl
  · rfl
  · exact (Category.comp_id (X := (component θ (c : P.freeQuotient.carrier)).functor.obj z) _).trans
      (CategoryTheory.Functor.map_id _ z)

/-- The comparison of exterior products along a left unitor. -/
theorem wordPure_unit {a : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a)) :
    (wordFunctor θ a).functor.map (extUnit Z x).hom =
      (wordMove θ (.word (.sym (.leftUnitor a))) (ext Z (generator Z) x)).hom ≫
        (V.monoidal.tensorUnit.lApp _).functor.map ((wordPure θ (a := .unit) (generator Z) x).hom ≫
          (V.pureIso (wordOne θ) (Iso.refl _)).hom) ≫ (V.leftPure _).hom := by
  have h := (StatementNotions.Functional.transExt_extUnit θ (a := a) x).trans
    (congrArg (fun f => _ ≫ _ ≫ Iso.hom f) (WordCells.extUnit_hom φ (a := a)
      ((wordFunctor θ a).functor.obj x)))
  let s : BinarySentence P.gen₁ (.tensor .unit a) a := .word (.sym (.leftUnitor a))
  let n : image (linear Z) (φ₀.sentence s) ≫ wordFunctor θ a ≅
      wordFunctor θ (.tensor .unit a) ≫ sentenceCat φ s :=
    θ.naturality (a := .tensor .unit a) (b := a) s
  have h₁ := shift_chase_one (wordFunctor θ a).functor (wordFunctor θ (.tensor .unit a)).functor
    (image (linear Z) (φ₀.sentence s)).functor (sentenceCat φ s).functor n.hom _
    (WordCells.extUnit_comp Z φ₀ (a := a) x) h
  refine h₁.trans (congrArg (fun f => _ ≫ (sentenceCat φ s).functor.map f ≫ _)
    (pair_chase V _ _ _ (map_wordPure θ (a := .unit) (b := a) (unitIso Z (generator Z)).inv (𝟙 x))
      ?_ ?_).symm)
  · rfl
  · exact (Category.comp_id (X := (component θ (a : P.freeQuotient.carrier)).functor.obj x) _).trans
      (CategoryTheory.Functor.map_id _ x)

/-- An equivalence of homomorphisms compares the vectors of words. -/
def wordTransport (hθ : θ.IsEquivalence) : WordTransport Z φ₀ φ where
  functor := wordFunctor θ
  isEquivalence a := Classification.isEquivalence_app hθ a
  move := wordMove θ
  pure := wordPure θ
  one := wordOne θ
  map_move s _ _ f := StatementNotions.Functional.map_transMap θ s f
  move_cell := wordMove_cell θ
  move_comp := wordMove_comp θ
  move_id := wordMove_id θ
  map_pure := map_wordPure θ
  pure_union := wordPure_union θ
  pure_assoc := wordPure_assoc θ
  pure_braid := wordPure_braid θ
  pure_unit := wordPure_unit θ

/-- **The vectors of a homomorphism are those of its model.** -/
theorem exists_sentenceVectors
    (h : (((Classification.freeCoordinates P).homomorphism φ₀).comp Z).IsEquivalentTo
      ((Classification.freeCoordinates P).homomorphism φ)) :
    ∃ f : ∀ g, (linear Z).obj (φ₀.obj g) ⟶ letterCat φ g,
      (∀ g, Bicategory.IsEquivalence (f g)) ∧
      ∀ {J : Type u} (c : ∀ g, J → letterCat φ g)
        (d : ∀ g, J → (linear Z).obj (φ₀.obj g)),
        (∀ g i, Nonempty ((f g).functor.obj (d g i) ≅ c g i)) →
          Nonempty (SentenceVectors Z φ₀ φ c d) := by
  obtain ⟨θ, hθ⟩ := h
  let W := wordTransport θ hθ
  exact ⟨fun g => W.functor (.of g), fun g => W.isEquivalence (.of g), fun c d e =>
    ⟨W.vectors (c := c) (d := d) fun g j => (e g j).some⟩⟩

end ShortProofs.TuraevViroExtended.Pieces

end
