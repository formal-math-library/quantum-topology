import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# The presentation of the oriented 2-dimensional bordism bicategory

Two generating objects, two elbows with the positive point first, four Morse cells and four cusps
(two on each point); there are no symmetry cells. The elbows in the other order of the ends are
those composed with braidings.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation.Free

/-- The two oriented points, the generating objects.

-/
inductive Point : Type
  /-- The positive point. -/
  | plus
  /-- The negative point. -/
  | minus

/-- The positive point, as a word. -/
abbrev plusWord : Word Point := .of .plus

/-- The negative point, as a word. -/
abbrev minusWord : Word Point := .of .minus

/-- The generating 1-morphisms: the two elbows, the positive point first in both.


-/
inductive Elbow : Word Point → Word Point → Type
  /-- From the two points to the empty manifold. -/
  | ev : Elbow (.tensor plusWord minusWord) .unit
  /-- From the empty manifold to the two points. -/
  | coev : Elbow .unit (.tensor plusWord minusWord)

/-- The elbow with the points as source, as a sentence. -/
abbrev evSentence : Sentence Elbow (.tensor plusWord minusWord) .unit := .of .ev

/-- The elbow with the points as target, as a sentence. -/
abbrev coevSentence : Sentence Elbow .unit (.tensor plusWord minusWord) := .of .coev

/-- The coevaluation with the negative point first, as a sentence. -/
abbrev coevTurned : Sentence Elbow .unit (.tensor minusWord plusWord) :=
  .comp coevSentence (.braiding plusWord minusWord)

/-- The zigzag of the positive point, as a sentence. -/
abbrev zigzagPlus : Sentence Elbow plusWord plusWord :=
  .comp (.rightUnitor plusWord) (.comp (.tensor (.id plusWord) coevTurned)
    (.comp (.assocInv plusWord minusWord plusWord)
      (.comp (.tensor evSentence (.id plusWord)) (.leftUnitor plusWord))))

/-- The zigzag of the negative point, as a sentence. -/
abbrev zigzagMinus : Sentence Elbow minusWord minusWord :=
  .comp (.leftUnitorInv minusWord) (.comp (.tensor coevTurned (.id minusWord))
    (.comp (.assoc minusWord plusWord minusWord)
      (.comp (.tensor (.id minusWord) evSentence) (.rightUnitorInv minusWord))))

/-- The generating 2-morphisms: the four oriented 2D Morse generators and four oriented cusp
generators, the death and the birth of a zigzag at each of the two points. The cusps on zigzags
through elbows in the other order are not generators.


-/
inductive Cell : ∀ {x y : Word Point}, Sentence Elbow x y → Sentence Elbow x y → Type
  /-- A circle is born. -/
  | circleBirth : Cell (.id .unit) (.comp coevSentence evSentence)
  /-- A circle dies. -/
  | circleDeath : Cell (.comp coevSentence evSentence) (.id .unit)
  /-- A saddle separates two elbows. -/
  | saddle : Cell (.comp evSentence coevSentence) (.id (.tensor plusWord minusWord))
  /-- A saddle joins two strands into elbows. -/
  | saddle' : Cell (.id (.tensor plusWord minusWord)) (.comp evSentence coevSentence)
  /-- A cusp cancels a zigzag of the positive point. -/
  | cuspPlusDeath : Cell zigzagPlus (.id plusWord)
  /-- A cusp creates a zigzag of the positive point. -/
  | cuspPlusBirth : Cell (.id plusWord) zigzagPlus
  /-- A cusp cancels a zigzag of the negative point. -/
  | cuspMinusDeath : Cell zigzagMinus (.id minusWord)
  /-- A cusp creates a zigzag of the negative point. -/
  | cuspMinusBirth : Cell (.id minusWord) zigzagMinus

/-- The oriented 2-dimensional bordism computad: two points, two elbows and eight 2-morphisms.


-/
def computad : SymmetricMonoidalComputad.{0} where
  Obj := Point
  Hom := Elbow
  Hom₂ := Cell

/-- The bicategory on the generators alone. -/
abbrev Gen : Type := computad.freePresentation.Free

/-- The positive point. -/
abbrev ptPlus : Gen := ⟨plusWord⟩

/-- The negative point. -/
abbrev ptMinus : Gen := ⟨minusWord⟩

/-- The elbow with the points as source. -/
abbrev ev : tensorObj ptPlus ptMinus ⟶ (unit : Gen) :=
  ofHom (P := computad.freePresentation) Elbow.ev

/-- The elbow with the points as target. -/
abbrev coev : (unit : Gen) ⟶ tensorObj ptPlus ptMinus :=
  ofHom (P := computad.freePresentation) Elbow.coev

/-- A generator as a 2-morphism. -/
abbrev gen {x y : Gen} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  ofHom₂ (P := computad.freePresentation) η

/-- The elbow cells of the two points. -/
abbrev cells : ElbowCells ptPlus ptMinus ev coev (braiding ptMinus ptPlus ≫ ev)
    (coev ≫ braiding ptPlus ptMinus) :=
  ElbowCells.ofFirst ⟨gen .saddle, gen .saddle'⟩ (gen .circleBirth) (gen .circleDeath)
    ⟨gen .cuspPlusDeath, gen .cuspPlusBirth⟩ ⟨gen .cuspMinusDeath, gen .cuspMinusBirth⟩

/-- The generating relations: 2D Morse relations, swallowtail, cusp flip and cusp inversion, with
their permuted variants.


-/
inductive Relation : ∀ {x y : Gen} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- The 2D Morse relations. -/
  | morse {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : cells.MorseRelation η θ) : Relation η θ
  /-- The swallowtail on the coevaluation. -/
  | swallowtail : Relation cells.swallowtail (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The swallowtail on the coevaluation, permuted. -/
  | swallowtailRev : Relation cells.swallowtailRev (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The swallowtail on the evaluation. -/
  | swallowtailEv : Relation cells.swallowtailEv (𝟙 ev)
  /-- The swallowtail on the evaluation, permuted. -/
  | swallowtailEvRev : Relation cells.swallowtailEvRev (𝟙 ev)
  /-- The eight cusp flips, four at each point. -/
  | cuspFlip {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : cells.CuspFlip η θ) : Relation η θ
  /-- A zigzag of the positive point cancelled, then created. -/
  | cuspInversionPlus :
      Relation (cells.cuspFst.hom ≫ cells.cuspFst.inv)
        (𝟙 (zigzagFst ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the positive point created, then cancelled. -/
  | cuspInversionPlus' : Relation (cells.cuspFst.inv ≫ cells.cuspFst.hom) (𝟙 (𝟙 ptPlus))
  /-- A zigzag of the negative point cancelled, then created. -/
  | cuspInversionMinus :
      Relation (cells.cuspSnd.hom ≫ cells.cuspSnd.inv)
        (𝟙 (zigzagSnd ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the negative point created, then cancelled. -/
  | cuspInversionMinus' : Relation (cells.cuspSnd.inv ≫ cells.cuspSnd.hom) (𝟙 (𝟙 ptMinus))

/-- The presentation of oriented 2-dimensional bordisms.

-/
def presentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun η θ ↦ Relation η θ

end Canon.Bord2.Oriented
