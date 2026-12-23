/-
Coloured words and vectors of sentences in the values of a symmetric monoidal homomorphism.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.FreeModel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearSystem
import Canon.Lemmas.StatementNotions.Functional.Diagonal

open CategoryTheory Bicategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open StatementNotions.Functional (linear image cell pointComp ext extHom extMap extAssoc extBraid
  extUnit unitIso generator)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₂ v₂ u₂ w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {B : SymMonBicat.{w₂, v₂, u₂}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {G₀ : Type u} (o : G₀ → B.carrier)
  {J : Type u} (e : ∀ g, J → (linear Z).obj (o g))

/-- The object of a coloured word in the values of a homomorphism. -/
def imageColour : ∀ a : FreeMonoidalCategory G₀, WordColour J a → (linear Z).obj (B.evalWord o a)
  | .of g, i => e g i
  | .unit, _ => generator Z
  | .tensor a b, X => ext Z (imageColour a X.1) (imageColour b X.2)

variable {P : SymmetricMonoidalPresentation.{u}} (φ₀ : P.Model B) (φ : P.Model V.toSymMonBicat)

/-- The category of a letter. -/
abbrev letterCat (g : P.gen₀) : FinSemisimpleLinCat.{w, v, u'} k := φ.obj g

variable (c : ∀ g, J → letterCat φ g)
  (d : ∀ g, J → (linear Z).obj (φ₀.obj g))

/-- The vectors of a sentence in the homomorphism. -/
abbrev imageHom {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (X : WordColour J a) (Y : WordColour J b) : Type v :=
  imageColour Z φ₀.obj d b Y ⟶
    (image (linear Z) (φ₀.sentence s)).functor.obj (imageColour Z φ₀.obj d a X)

/-- The vectors of sentences in the homomorphism `Z`, on the values of `φ₀`, as those in `φ`. -/
structure SentenceVectors where
  /-- The vectors of a sentence correspond. -/
  equiv {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) (X : WordColour J a)
    (Y : WordColour J b) : imageHom Z φ₀ d s X Y ≃ₗ[k] pieceHom V (letterCat φ) φ.hom c s X Y
  equiv_cell {a b : FreeMonoidalCategory P.gen₀} {s s' : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ s s') (X : WordColour J a) (Y : WordColour J b)
    (v : imageHom Z φ₀ d s X Y) :
    equiv s' X Y (v ≫ cell (linear Z) _ (φ₀.paragraph p)) =
      pieceCell V (letterCat φ) φ.hom c (φ.paragraph p) X Y (equiv s X Y v)
  equiv_glue {a b b' : FreeMonoidalCategory P.gen₀} (t : BinarySentence P.gen₁ b b')
    (s : BinarySentence P.gen₁ a b) (X : WordColour J a) (z : WordColour J b)
    (Y : WordColour J b') (v : imageHom Z φ₀ d s X z) (q : imageHom Z φ₀ d t z Y) :
    equiv (t.comp s) X Y (q ≫ (image (linear Z) (φ₀.sentence t)).functor.map v ≫
        (pointComp (linear Z) _ (φ₀.sentence s) (φ₀.sentence t)).inv) =
      pieceGlue V (letterCat φ) φ.hom c t s X z Y (equiv s X z v) (equiv t z Y q)
  equiv_union {a b a' b' : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (t : BinarySentence P.gen₁ a' b') (X : WordColour J a) (Y : WordColour J b)
    (X' : WordColour J a') (Y' : WordColour J b') (v : imageHom Z φ₀ d s X Y)
    (q : imageHom Z φ₀ d t X' Y') :
    equiv (s.tensor t) (X, X') (Y, Y') (extHom Z v q ≫
        (extMap Z (φ₀.sentence s) (φ₀.sentence t) _ _).inv) =
      pieceUnion V (letterCat φ) φ.hom c s t X Y X' Y' (equiv s X Y v) (equiv t X' Y' q)
  equiv_id (a : FreeMonoidalCategory P.gen₀) (X : WordColour J a) :
    equiv (.word (.sym (.id a))) X X (unitIso Z _).inv = (symPure V (letterCat φ) c (.id a) X).inv
  equiv_assoc (a b b' : FreeMonoidalCategory P.gen₀) (X : WordColour J ((a.tensor b).tensor b')) :
    equiv (.word (.sym (.assoc a b b'))) X (symbolPerm (.assoc a b b') X)
        (extAssoc Z _ _ _).inv = (symPure V (letterCat φ) c (.assoc a b b') X).inv
  equiv_braid (a b : FreeMonoidalCategory P.gen₀) (X : WordColour J (a.tensor b)) :
    equiv (.word (.sym (.braid a b))) X (symbolPerm (.braid a b) X)
        (extBraid Z _ _).inv = (symPure V (letterCat φ) c (.braid a b) X).inv
  equiv_leftUnitor (a : FreeMonoidalCategory P.gen₀) (X : WordColour J (.tensor .unit a)) :
    equiv (.word (.sym (.leftUnitor a))) X (symbolPerm (.leftUnitor a) X)
        (extUnit Z _).inv = (symPure V (letterCat φ) c (.leftUnitor a) X).inv

end ShortProofs.TuraevViroExtended.Pieces

end
