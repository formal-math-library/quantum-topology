import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# The presentation of the unoriented 2-dimensional bordism bicategory

One generating object, two elbows, and ten 2-morphisms: four Morse cells (cup, cap and two
saddles), two cusps and four symmetry cells, subject to relations among them.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation.Free

/-- The generating 1-morphisms: the two elbows.

-/
inductive Elbow : Word Unit → Word Unit → Type
  /-- From two points to the empty manifold. -/
  | ev : Elbow (.tensor (.of ()) (.of ())) .unit
  /-- From the empty manifold to two points. -/
  | coev : Elbow .unit (.tensor (.of ()) (.of ()))

/-- The point, as a word. -/
abbrev ptWord : Word Unit := .of ()

/-- The elbow with two points as source, as a sentence. -/
abbrev evSentence : Sentence Elbow (.tensor ptWord ptWord) .unit := .of .ev

/-- The elbow with two points as target, as a sentence. -/
abbrev coevSentence : Sentence Elbow .unit (.tensor ptWord ptWord) := .of .coev

/-- The zigzag of the point, as a sentence. -/
abbrev zigzagSentence : Sentence Elbow ptWord ptWord :=
  .comp (.rightUnitor ptWord) (.comp (.tensor (.id ptWord) coevSentence)
    (.comp (.assocInv ptWord ptWord ptWord)
      (.comp (.tensor evSentence (.id ptWord)) (.leftUnitor ptWord))))

/-- The generating 2-morphisms: the 2D Morse generators, the cusp generators and the symmetry
generators.


-/
inductive Cell : ∀ {x y : Word Unit}, Sentence Elbow x y → Sentence Elbow x y → Type
  /-- A circle is born. -/
  | cup : Cell (.id .unit) (.comp coevSentence evSentence)
  /-- A circle dies. -/
  | cap : Cell (.comp coevSentence evSentence) (.id .unit)
  /-- A saddle separates two elbows. -/
  | saddle : Cell (.comp evSentence coevSentence) (.id (.tensor ptWord ptWord))
  /-- A saddle joins two strands into elbows. -/
  | saddle' : Cell (.id (.tensor ptWord ptWord)) (.comp evSentence coevSentence)
  /-- A cusp cancels a zigzag. -/
  | cuspDeath : Cell zigzagSentence (.id ptWord)
  /-- A cusp creates a zigzag. -/
  | cuspBirth : Cell (.id ptWord) zigzagSentence
  /-- The twist of the elbow with two points as source is removed. -/
  | evUntwist : Cell (.comp (.braiding ptWord ptWord) evSentence) evSentence
  /-- The elbow with two points as source is twisted. -/
  | evTwist : Cell evSentence (.comp (.braiding ptWord ptWord) evSentence)
  /-- The twist of the elbow with two points as target is removed. -/
  | coevUntwist : Cell (.comp coevSentence (.braiding ptWord ptWord)) coevSentence
  /-- The elbow with two points as target is twisted. -/
  | coevTwist : Cell coevSentence (.comp coevSentence (.braiding ptWord ptWord))

/-- The generators of unoriented 2-dimensional bordisms, as in the figure of generators: one
point, two elbows and ten 2-morphisms, forming the layers `G₂`, `G₁`, `G₀` of the presentation.
The relations are `Relation`, joined to these generators in `presentation`.


-/
def computad : SymmetricMonoidalComputad.{0} where
  Obj := Unit
  Hom := Elbow
  Hom₂ := Cell

/-- The bicategory on the generators alone. -/
abbrev Gen : Type := computad.freePresentation.Free

/-- The point. -/
abbrev pt : Gen := ⟨ptWord⟩

/-- The elbow with two points as source. -/
abbrev ev : tensorObj pt pt ⟶ (unit : Gen) := ofHom (P := computad.freePresentation) Elbow.ev

/-- The elbow with two points as target. -/
abbrev coev : (unit : Gen) ⟶ tensorObj pt pt := ofHom (P := computad.freePresentation) Elbow.coev

/-- A generator as a 2-morphism. -/
abbrev gen {x y : Gen} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  ofHom₂ (P := computad.freePresentation) η

/-- The two cusps. -/
abbrev cusp : CellPair (zigzagFst ev coev) (𝟙 pt) := ⟨gen .cuspDeath, gen .cuspBirth⟩

/-- The cusps on the reflected zigzag: both elbows are twisted and the zigzag is turned. -/
abbrev cuspReflected : CellPair (zigzagSnd ev coev) (𝟙 pt) :=
  let l := (leftUnitor pt).inv
  let α := (associator pt pt pt).hom
  let r := (rightUnitor pt).inv
  let i := 𝟙 (𝟙 pt)
  let c := tensorHom (coev ≫ braiding pt pt) (𝟙 pt)
  let w := α ≫ tensorHom (𝟙 pt) ev ≫ r
  ⟨l ◁ tensorHom₂ (gen .coevTwist) i ▷ w ≫
      l ◁ c ◁ α ◁ tensorHom₂ i (gen .evTwist) ▷ r ≫
      (zigzagFlip ev coev).hom ≫ gen .cuspDeath,
    gen .cuspBirth ≫ (zigzagFlip ev coev).inv ≫
      l ◁ c ◁ α ◁ tensorHom₂ i (gen .evUntwist) ▷ r ≫
      l ◁ tensorHom₂ (gen .coevUntwist) i ▷ w⟩

/-- The elbow cells of the point. -/
abbrev cells : ElbowCells pt pt ev coev ev coev where
  saddle := ⟨gen .saddle, gen .saddle'⟩
  saddle' := ⟨gen .saddle, gen .saddle'⟩
  cup := gen .cup
  cap := gen .cap
  cuspFst := cusp
  cuspSnd := cuspReflected
  cuspFst' := cuspReflected
  cuspSnd' := cusp
  cup' := gen .cup
  cap' := gen .cap

/-- The generating relations: Morse cancellations, cusp inversion, swallowtail, cusp flip, the
symmetry cells are inverse and square to the syllepsis, and they are compatible with cup and cap.


-/
inductive Relation : ∀ {x y : Gen} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- The 2D Morse relations. -/
  | morse {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : cells.MorseRelation η θ) : Relation η θ
  /-- A zigzag cancelled, then created. -/
  | cuspInversion : Relation (cusp.hom ≫ cusp.inv) (𝟙 (zigzagFst ev coev))
  /-- A zigzag created, then cancelled. -/
  | cuspInversion' : Relation (cusp.inv ≫ cusp.hom) (𝟙 (𝟙 pt))
  /-- The swallowtail. -/
  | swallowtail : Relation cells.swallowtail (𝟙 coev)
  /-- The swallowtail, reflected. -/
  | swallowtailEv : Relation cells.swallowtailEv (𝟙 ev)
  /-- The cusp flips; with one point their four types are four equations. -/
  | cuspFlip {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : cells.CuspFlip η θ) : Relation η θ
  /-- The symmetry cells of the evaluation are inverse. -/
  | evTwistUntwist : Relation (gen .evTwist ≫ gen .evUntwist) (𝟙 ev)
  /-- The symmetry cells of the evaluation are inverse. -/
  | evUntwistTwist : Relation (gen .evUntwist ≫ gen .evTwist) (𝟙 (braiding pt pt ≫ ev))
  /-- The symmetry cells of the coevaluation are inverse. -/
  | coevTwistUntwist : Relation (gen .coevTwist ≫ gen .coevUntwist) (𝟙 coev)
  /-- The symmetry cells of the coevaluation are inverse. -/
  | coevUntwistTwist : Relation (gen .coevUntwist ≫ gen .coevTwist) (𝟙 (coev ≫ braiding pt pt))
  /-- Two symmetry cells of the evaluation make the syllepsis. -/
  | evTwistTwice :
      Relation (gen .evTwist ≫ braiding pt pt ◁ gen .evTwist) (evBraidTwice ev).hom
  /-- Two symmetry cells of the coevaluation make the syllepsis. -/
  | coevTwistTwice :
      Relation (gen .coevTwist ≫ gen .coevTwist ▷ braiding pt pt) (coevBraidTwice coev).hom
  /-- The cap does not see which elbow was twisted. -/
  | symmetryCap :
      Relation (coev ◁ gen .evUntwist ≫ gen .cap)
        ((α_ coev (braiding pt pt) ev).inv ≫ gen .coevUntwist ▷ ev ≫ gen .cap)
  /-- The cup does not see which elbow was twisted. -/
  | symmetryCup :
      Relation (gen .cup ≫ coev ◁ gen .evTwist)
        (gen .cup ≫ gen .coevTwist ▷ ev ≫ (α_ coev (braiding pt pt) ev).hom)

/-- The generators and relations of the unoriented presentation, as one piece of data. That the
bicategory it presents is the unoriented bordism bicategory is the separate theorem
`unorientedBordism_presentation`.

-/
def presentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun η θ ↦ Relation η θ

end Canon.Bord2.Unoriented
