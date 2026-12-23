/-
The values of a homomorphism at words, compared with a model: the vectors of sentences correspond.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ImageColour
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.PureChase
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transport

open CategoryTheory Bicategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open StatementNotions.Functional (linear image cell pointComp ext extHom extMap extAssoc extBraid
  extUnit unitIso generator)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₂ v₂ u₂ w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {B : SymMonBicat.{w₂, v₂, u₂}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
  {P : SymmetricMonoidalPresentation.{u}} (φ₀ : P.Model B) (φ : P.Model V.toSymMonBicat)

/-- The functor of a sentence in a model. -/
abbrev sentenceCat {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) :
    wordCat V (letterCat φ) a ⟶ wordCat V (letterCat φ) b :=
  sentenceMap V (letterCat φ) φ.hom s

/-- Equivalences from the values of `Z` on the words of `φ₀` to those of `φ`, compatible with
sentences, paragraphs and exterior products. -/
structure WordTransport where
  /-- The functor at a word. -/
  functor (a : FreeMonoidalCategory P.gen₀) :
    (linear Z).obj (φ₀.word a) ⟶ wordCat V (letterCat φ) a
  isEquivalence (a : FreeMonoidalCategory P.gen₀) : Bicategory.IsEquivalence (functor a)
  /-- The comparison along a sentence. -/
  move {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (x : (linear Z).obj (φ₀.word a)) :
    (functor b).functor.obj ((image (linear Z) (φ₀.sentence s)).functor.obj x) ≅
      (sentenceCat φ s).functor.obj ((functor a).functor.obj x)
  /-- The comparison of exterior products. -/
  pure {a b : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) : (functor (a.tensor b)).functor.obj (ext Z x y) ≅
      V.box.pure ((functor a).functor.obj x) ((functor b).functor.obj y)
  /-- The comparison of the generators. -/
  one : (functor .unit).functor.obj (generator Z) ≅ V.unitObj
  map_move {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    {x x' : (linear Z).obj (φ₀.word a)} (f : x ⟶ x') :
    (functor b).functor.map ((image (linear Z) (φ₀.sentence s)).functor.map f) ≫ (move s x').hom =
      (move s x).hom ≫ (sentenceCat φ s).functor.map ((functor a).functor.map f)
  move_cell {a b : FreeMonoidalCategory P.gen₀} {s s' : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ s s') (x : (linear Z).obj (φ₀.word a)) :
    (functor b).functor.map (cell (linear Z) x (φ₀.paragraph p)) ≫ (move s' x).hom =
      (move s x).hom ≫ NatTrans.app (show sentenceCat φ s ⟶ sentenceCat φ s' from φ.paragraph p)
        ((functor a).functor.obj x)
  move_comp {a b c : FreeMonoidalCategory P.gen₀} (t : BinarySentence P.gen₁ b c)
    (s : BinarySentence P.gen₁ a b) (x : (linear Z).obj (φ₀.word a)) :
    (functor c).functor.map (pointComp (linear Z) x (φ₀.sentence s) (φ₀.sentence t)).hom ≫
        (move t _).hom ≫ (sentenceCat φ t).functor.map (move s x).hom =
      (move (t.comp s) x).hom
  move_id (a : FreeMonoidalCategory P.gen₀) (x : (linear Z).obj (φ₀.word a)) :
    (functor a).functor.map (unitIso Z x).hom = (move (.word (.sym (.id a))) x).hom
  map_pure {a b : FreeMonoidalCategory P.gen₀} {x x' : (linear Z).obj (φ₀.word a)}
    {y y' : (linear Z).obj (φ₀.word b)} (f : x ⟶ x') (g : y ⟶ y') :
    (functor (a.tensor b)).functor.map (extHom Z f g) ≫ (pure x' y').hom =
      (pure x y).hom ≫ V.box.pureHom ((functor a).functor.map f) ((functor b).functor.map g)
  pure_union {a b a' b' : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (t : BinarySentence P.gen₁ a' b') (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word a')) :
    (functor (b.tensor b')).functor.map (extMap Z (φ₀.sentence s) (φ₀.sentence t) x y).hom ≫
        (pure _ _).hom ≫ V.box.pureHom (move s x).hom (move t y).hom =
      (move (s.tensor t) (ext Z x y)).hom ≫
        (sentenceCat φ (s.tensor t)).functor.map (pure x y).hom ≫
          (V.box.mapPure (sentenceCat φ s) (sentenceCat φ t) _ _).hom
  pure_assoc {a b c : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) (z : (linear Z).obj (φ₀.word c)) :
    (functor (a.tensor (b.tensor c))).functor.map (extAssoc Z x y z).hom ≫
        (pure (b := b.tensor c) x (ext Z y z)).hom ≫ (V.pureIso (Iso.refl _) (pure y z)).hom =
      (move (.word (.sym (.assoc a b c))) (ext Z (ext Z x y) z)).hom ≫
        (V.monoidal.assocApp _ _ _).functor.map
          ((pure (a := a.tensor b) (ext Z x y) z).hom ≫
            (V.pureIso (pure x y) (Iso.refl _)).hom) ≫ (V.assocPure _ _ _).hom
  pure_braid {a b : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a))
    (y : (linear Z).obj (φ₀.word b)) :
    (functor (b.tensor a)).functor.map (extBraid Z x y).hom ≫ (pure y x).hom =
      (move (.word (.sym (.braid a b))) (ext Z x y)).hom ≫
        (V.symmetric.braiding.bApp _ _).functor.map (pure x y).hom ≫ (V.braidPure _ _).hom
  pure_unit {a : FreeMonoidalCategory P.gen₀} (x : (linear Z).obj (φ₀.word a)) :
    (functor a).functor.map (extUnit Z x).hom =
      (move (.word (.sym (.leftUnitor a))) (ext Z (generator Z) x)).hom ≫
        (V.monoidal.tensorUnit.lApp _).functor.map ((pure (a := .unit) (generator Z) x).hom ≫
          (V.pureIso one (Iso.refl _)).hom) ≫ (V.leftPure _).hom

namespace WordTransport

variable {Z φ₀ φ} {J : Type u} {c : ∀ g, J → letterCat φ g} {d : ∀ g, J → (linear Z).obj (φ₀.obj g)}
  (W : WordTransport Z φ₀ φ) (i : ∀ g j, (W.functor (.of g)).functor.obj (d g j) ≅ c g j)

/-- The objects of coloured words correspond. -/
def colourIso : ∀ (a : FreeMonoidalCategory P.gen₀) (X : WordColour J a),
    (W.functor a).functor.obj (imageColour Z φ₀.obj d a X) ≅ colourPure V (letterCat φ) c a X
  | .of g, j => i g j
  | .unit, _ => W.one
  | .tensor a b, X => W.pure (a := a) (b := b) _ _ ≪≫ V.pureIso (colourIso a X.1) (colourIso b X.2)

/-- The vectors of sentences correspond. -/
def equiv {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) (X : WordColour J a)
    (Y : WordColour J b) : imageHom Z φ₀ d s X Y ≃ₗ[k] pieceHom V (letterCat φ) φ.hom c s X Y :=
  haveI := Classification.isEquivalence_functor (W.isEquivalence b)
  LinearEquiv.ofBijective ((W.functor b).functor.mapLinearMap k)
      ((Functor.FullyFaithful.ofFullyFaithful (W.functor b).functor).map_bijective _ _) ≪≫ₗ
    Linear.homCongr k (W.colourIso i b Y) (W.move s _ ≪≫
      (sentenceCat φ s).functor.mapIso (W.colourIso i a X))

/-- The correspondence of vectors, spelled out. -/
theorem equiv_apply {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (X : WordColour J a) (Y : WordColour J b) (v : imageHom Z φ₀ d s X Y) :
    W.equiv i s X Y v = (W.colourIso i b Y).inv ≫ (W.functor b).functor.map v ≫
      (W.move s _).hom ≫ (sentenceCat φ s).functor.map (W.colourIso i a X).hom :=
  (Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _)

/-- The correspondence is compatible with paragraphs. -/
theorem equiv_cell {a b : FreeMonoidalCategory P.gen₀} {s s' : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ s s') (X : WordColour J a) (Y : WordColour J b)
    (v : imageHom Z φ₀ d s X Y) :
    W.equiv i s' X Y (v ≫ cell (linear Z) _ (φ₀.paragraph p)) =
      pieceCell V (letterCat φ) φ.hom c (φ.paragraph p) X Y (W.equiv i s X Y v) := by
  let η : sentenceCat φ s ⟶ sentenceCat φ s' := φ.paragraph p
  refine (W.equiv_apply i _ _ _ _).trans (Eq.trans ?_
    ((pieceCell_apply V (letterCat φ) φ.hom c η X Y _).trans
      (congrArg (· ≫ _) (W.equiv_apply i s X Y v))).symm)
  rw [Functor.map_comp, Category.assoc, reassoc_of% (W.move_cell p)]
  have h := NatTrans.naturality η (W.colourIso i a X).hom
  simp only [Category.assoc]
  rw [← h]

/-- The correspondence is compatible with gluing. -/
theorem equiv_glue {a b b' : FreeMonoidalCategory P.gen₀} (t : BinarySentence P.gen₁ b b')
    (s : BinarySentence P.gen₁ a b) (X : WordColour J a) (z : WordColour J b)
    (Y : WordColour J b') (v : imageHom Z φ₀ d s X z) (q : imageHom Z φ₀ d t z Y) :
    W.equiv i (t.comp s) X Y (q ≫ (image (linear Z) (φ₀.sentence t)).functor.map v ≫
        (pointComp (linear Z) _ (φ₀.sentence s) (φ₀.sentence t)).inv) =
      pieceGlue V (letterCat φ) φ.hom c t s X z Y (W.equiv i s X z v) (W.equiv i t z Y q) := by
  refine (W.equiv_apply i _ _ _ _).trans (Eq.trans ?_
    ((pieceGlue_apply V (letterCat φ) φ.hom c t s X z Y _ _).trans
      (congrArg₂ (fun f g => g ≫ (sentenceCat φ t).functor.map f) (W.equiv_apply i s X z v)
        (W.equiv_apply i t z Y q))).symm)
  let E := (W.functor b').functor
  let T := (sentenceCat φ t).functor
  let e := pointComp (linear Z) (imageColour Z φ₀.obj d a X) (φ₀.sentence s) (φ₀.sentence t)
  have h₁ : E.map e.inv ≫ (W.move (t.comp s) _).hom = (W.move t _).hom ≫ T.map (W.move s _).hom :=
    (Iso.inv_comp_eq (E.mapIso e)).2 (W.move_comp t s _).symm
  have h₂ : E.map ((image (linear Z) (φ₀.sentence t)).functor.map v ≫ e.inv) ≫
      (W.move (t.comp s) _).hom = (W.move t _).hom ≫ T.map ((W.functor b).functor.map v) ≫
        T.map (W.move s _).hom := by
    refine (congrArg (· ≫ _) (E.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (W.map_move t v)).trans (Category.assoc _ _ _)))
  have h₃ : T.map (W.colourIso i b z).hom ≫ T.map (W.colourIso i b z).inv = 𝟙 _ :=
    (T.mapIso (W.colourIso i b z)).hom_inv_id
  simp only [Functor.map_comp, Category.assoc]
  refine congrArg (fun f => _ ≫ _ ≫ f) ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans ?_
  rw [reassoc_of% h₃]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The correspondence is compatible with unions. -/
theorem equiv_union {a b a' b' : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (t : BinarySentence P.gen₁ a' b') (X : WordColour J a) (Y : WordColour J b)
    (X' : WordColour J a') (Y' : WordColour J b') (v : imageHom Z φ₀ d s X Y)
    (q : imageHom Z φ₀ d t X' Y') :
    W.equiv i (s.tensor t) (X, X') (Y, Y') (extHom Z v q ≫
        (extMap Z (φ₀.sentence s) (φ₀.sentence t) _ _).inv) =
      pieceUnion V (letterCat φ) φ.hom c s t X Y X' Y' (W.equiv i s X Y v)
        (W.equiv i t X' Y' q) := by
  refine (W.equiv_apply (X := (X, X')) (Y := (Y, Y')) i (s.tensor t) _).trans (Eq.trans ?_
    ((pieceUnion_apply V (letterCat φ) φ.hom c s t X Y X' Y' _ _).trans
      (congrArg₂ (fun f g => V.box.pureHom f g ≫ _) (W.equiv_apply i s X Y v)
        (W.equiv_apply i t X' Y' q))).symm)
  exact union_chase V (sentenceCat φ s) (sentenceCat φ t) (W.functor (b.tensor b')).functor
    (extHom Z v q) (extMap Z (φ₀.sentence s) (φ₀.sentence t) _ _) (W.pure _ _) (W.pure _ _)
    (W.pure _ _) (W.move (s.tensor t) _).hom _ _ _ _ _ _ _ _ (W.pure_union s t _ _)
    (W.map_pure v q)

/-- The correspondence at identities. -/
theorem equiv_id (a : FreeMonoidalCategory P.gen₀) (X : WordColour J a) :
    W.equiv i (.word (.sym (.id a))) X X (unitIso Z _).inv =
      (symPure V (letterCat φ) c (.id a) X).inv := by
  refine (W.equiv_apply i _ _ _ _).trans ?_
  let E := (W.functor a).functor
  let κ := W.colourIso i a X
  let e := unitIso Z (imageColour Z φ₀.obj d a X)
  have h₁ : E.map e.inv ≫ (W.move (.word (.sym (.id a))) _).hom = 𝟙 _ :=
    (Iso.inv_comp_eq (E.mapIso e)).2 ((W.move_id a _).symm.trans (Category.comp_id _).symm)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((congrArg (κ.inv ≫ ·)
    ((congrArg (· ≫ κ.hom) h₁).trans (Category.id_comp _))).trans κ.inv_hom_id)

/-- The correspondence at associators. -/
theorem equiv_assoc (a b b' : FreeMonoidalCategory P.gen₀)
    (X : WordColour J ((a.tensor b).tensor b')) :
    W.equiv i (.word (.sym (.assoc a b b'))) X (symbolPerm (.assoc a b b') X)
        (extAssoc Z _ _ _).inv = (symPure V (letterCat φ) c (.assoc a b b') X).inv := by
  refine (W.equiv_apply i _ _ _ _).trans ?_
  let x := imageColour Z φ₀.obj d a X.1.1
  let y := imageColour Z φ₀.obj d b X.1.2
  let z := imageColour Z φ₀.obj d b' X.2
  exact assoc_chase V (W.functor (a.tensor (b.tensor b'))).functor (extAssoc Z x y z)
    (W.pure (b := b.tensor b') x (ext Z y z)) (W.pure y z) (W.pure (a := a.tensor b) (ext Z x y) z)
    (W.pure x y) (W.move (.word (.sym (.assoc a b b'))) (ext Z (ext Z x y) z)).hom
    (W.pure_assoc x y z) (W.colourIso i a X.1.1) (W.colourIso i b X.1.2) (W.colourIso i b' X.2)

/-- The correspondence at exchanges. -/
theorem equiv_braid (a b : FreeMonoidalCategory P.gen₀) (X : WordColour J (a.tensor b)) :
    W.equiv i (.word (.sym (.braid a b))) X (symbolPerm (.braid a b) X)
        (extBraid Z _ _).inv = (symPure V (letterCat φ) c (.braid a b) X).inv := by
  refine (W.equiv_apply i _ _ _ _).trans ?_
  exact braid_chase V (W.functor (b.tensor a)).functor (extBraid Z _ _) (W.pure _ _) (W.pure _ _) _
    (W.pure_braid _ _) _ _

/-- The correspondence at left unitors. -/
theorem equiv_leftUnitor (a : FreeMonoidalCategory P.gen₀) (X : WordColour J (.tensor .unit a)) :
    W.equiv i (.word (.sym (.leftUnitor a))) X (symbolPerm (.leftUnitor a) X)
        (extUnit Z _).inv = (symPure V (letterCat φ) c (.leftUnitor a) X).inv := by
  refine (W.equiv_apply i _ _ _ _).trans ?_
  let x := imageColour Z φ₀.obj d a X.2
  exact leftUnitor_chase V (W.functor a).functor (extUnit Z x) (W.pure (a := .unit) (generator Z) x)
    W.one (W.move (.word (.sym (.leftUnitor a))) (ext Z (generator Z) x)).hom (W.pure_unit x)
    (W.colourIso i a X.2)

/-- The vectors of sentences in a homomorphism and in a model it is compared with. -/
def vectors : SentenceVectors Z φ₀ φ c d where
  equiv := W.equiv i
  equiv_cell := W.equiv_cell i
  equiv_glue := W.equiv_glue i
  equiv_union := W.equiv_union i
  equiv_id := W.equiv_id i
  equiv_assoc := W.equiv_assoc i
  equiv_braid := W.equiv_braid i
  equiv_leftUnitor := W.equiv_leftUnitor i

end WordTransport

end ShortProofs.TuraevViroExtended.Pieces

end
