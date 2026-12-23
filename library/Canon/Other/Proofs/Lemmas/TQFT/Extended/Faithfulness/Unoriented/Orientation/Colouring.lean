import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.FlipCells
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented

/-!
# Orientations of sentences of the unoriented presentation

An orientation of a sentence of the unoriented presentation chooses a signed point for each of its
points so that every elbow joins two different signs. Oriented sentences have elbows in both orders
of the signs, cusps on both points and symmetry cells between the orders; they are read back in
the unoriented bicategory by forgetting the signs.

## Main definitions

* `Bord2.Unoriented.SignedElbow`, `Bord2.Unoriented.signedComputad`: signed elbows, cusps and
  symmetry cells.
* `Bord2.Unoriented.Orients`: an orientation of a sentence.
* `Bord2.Unoriented.forgetSigns`: the reading in the unoriented bicategory.

## Main results

* `Bord2.Unoriented.Orients.evalHom_heq`: an orientation does not change the value of a sentence.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Oriented (Point)

/-- Elbows with two different signs at their ends, in either order. -/
inductive SignedElbow : Word Point → Word Point → Type
  /-- From two points to the empty manifold. -/
  | ev {p q : Point} (h : p ≠ q) : SignedElbow (.tensor (.of p) (.of q)) .unit
  /-- From the empty manifold to two points. -/
  | coev {p q : Point} (h : p ≠ q) : SignedElbow .unit (.tensor (.of p) (.of q))

/-- The zigzag of a signed point. -/
abbrev signedZigzag {p q : Point} (h : p ≠ q) : Sentence SignedElbow (.of p) (.of p) :=
  .comp (.rightUnitor (.of p)) (.comp (.tensor (.id (.of p)) (.of (.coev h.symm)))
    (.comp (.assocInv (.of p) (.of q) (.of p))
      (.comp (.tensor (.of (.ev h)) (.id (.of p))) (.leftUnitor (.of p)))))

/-- Cusps on both points and symmetry cells between the two orders of the signs. -/
inductive SignedCell :
    ∀ {x y : Word Point}, Sentence SignedElbow x y → Sentence SignedElbow x y → Type
  /-- A cusp cancels a zigzag. -/
  | cuspDeath {p q : Point} (h : p ≠ q) : SignedCell (signedZigzag h) (.id (.of p))
  /-- A cusp creates a zigzag. -/
  | cuspBirth {p q : Point} (h : p ≠ q) : SignedCell (.id (.of p)) (signedZigzag h)
  /-- A twist of the evaluation is removed. -/
  | evUntwist {p q : Point} (h : p ≠ q) :
      SignedCell (.comp (.braiding (.of p) (.of q)) (.of (.ev h.symm))) (.of (.ev h))
  /-- The evaluation is twisted. -/
  | evTwist {p q : Point} (h : p ≠ q) :
      SignedCell (.of (.ev h)) (.comp (.braiding (.of p) (.of q)) (.of (.ev h.symm)))
  /-- A twist of the coevaluation is removed. -/
  | coevUntwist {p q : Point} (h : p ≠ q) :
      SignedCell (.comp (.of (.coev h.symm)) (.braiding (.of q) (.of p))) (.of (.coev h))
  /-- The coevaluation is twisted. -/
  | coevTwist {p q : Point} (h : p ≠ q) :
      SignedCell (.of (.coev h)) (.comp (.of (.coev h.symm)) (.braiding (.of q) (.of p)))

/-- The computad of signed elbows, cusps and symmetry cells. -/
@[reducible]
def signedComputad : SymmetricMonoidalComputad.{0} where
  Obj := Point
  Hom := SignedElbow
  Hom₂ := SignedCell

/-- Signed sentences and cells read in the unoriented bicategory. -/
@[reducible]
def forgetSigns : signedComputad.Interpretation presentation.Free where
  obj _ := point
  hom
    | .ev _ => evHom
    | .coev _ => coevHom
  hom₂
    | .cuspDeath _ => genCell .cuspDeath
    | .cuspBirth _ => genCell .cuspBirth
    | .evUntwist _ => genCell .evUntwist
    | .evTwist _ => genCell .evTwist
    | .coevUntwist _ => genCell .coevUntwist
    | .coevTwist _ => genCell .coevTwist

/-- A choice of a sign for each letter of a word. -/
inductive OrientsWord : Word Unit → Word Point → Prop
  /-- The empty word. -/
  | unit : OrientsWord .unit .unit
  /-- A letter. -/
  | of (p : Point) : OrientsWord (.of ()) (.of p)
  /-- A product. -/
  | tensor {v₁ v₂ : Word Unit} {x₁ x₂ : Word Point} (h₁ : OrientsWord v₁ x₁)
      (h₂ : OrientsWord v₂ x₂) : OrientsWord (.tensor v₁ v₂) (.tensor x₁ x₂)

/-- An orientation of a sentence: signs for all its points, different at the ends of each elbow. -/
inductive Orients : ∀ {v w : Word Unit}, Sentence Elbow v w →
    ∀ {x y : Word Point}, Sentence SignedElbow x y → Prop
  /-- An evaluation. -/
  | ev {p q : Point} (h : p ≠ q) : Orients evSentence (.of (.ev h))
  /-- A coevaluation. -/
  | coev {p q : Point} (h : p ≠ q) : Orients coevSentence (.of (.coev h))
  /-- An identity. -/
  | id {v : Word Unit} {x : Word Point} (h : OrientsWord v x) : Orients (.id v) (.id x)
  /-- The inverse of an identity. -/
  | idInv {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
      Orients (.idInv v) (.idInv x)
  /-- An associator. -/
  | assoc {u v w : Word Unit} {x y z : Word Point} (hu : OrientsWord u x) (hv : OrientsWord v y)
      (hw : OrientsWord w z) : Orients (.assoc u v w) (.assoc x y z)
  /-- The inverse of an associator. -/
  | assocInv {u v w : Word Unit} {x y z : Word Point} (hu : OrientsWord u x)
      (hv : OrientsWord v y) (hw : OrientsWord w z) :
      Orients (.assocInv u v w) (.assocInv x y z)
  /-- A left unitor. -/
  | leftUnitor {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
      Orients (.leftUnitor v) (.leftUnitor x)
  /-- The inverse of a left unitor. -/
  | leftUnitorInv {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
      Orients (.leftUnitorInv v) (.leftUnitorInv x)
  /-- A right unitor. -/
  | rightUnitor {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
      Orients (.rightUnitor v) (.rightUnitor x)
  /-- The inverse of a right unitor. -/
  | rightUnitorInv {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
      Orients (.rightUnitorInv v) (.rightUnitorInv x)
  /-- A braiding. -/
  | braiding {u v : Word Unit} {x y : Word Point} (hu : OrientsWord u x) (hv : OrientsWord v y) :
      Orients (.braiding u v) (.braiding x y)
  /-- The inverse of a braiding. -/
  | braidingInv {u v : Word Unit} {x y : Word Point} (hu : OrientsWord u x)
      (hv : OrientsWord v y) : Orients (.braidingInv u v) (.braidingInv x y)
  /-- A composite. -/
  | comp {u v w : Word Unit} {x y z : Word Point} {f : Sentence Elbow u v} {g : Sentence Elbow v w}
      {f' : Sentence SignedElbow x y} {g' : Sentence SignedElbow y z} (hf : Orients f f')
      (hg : Orients g g') : Orients (.comp f g) (.comp f' g')
  /-- A tensor product. -/
  | tensor {u u' v v' : Word Unit} {x x' y y' : Word Point} {f : Sentence Elbow u u'}
      {g : Sentence Elbow v v'} {f' : Sentence SignedElbow x x'} {g' : Sentence SignedElbow y y'}
      (hf : Orients f f') (hg : Orients g g') : Orients (.tensor f g) (.tensor f' g')

/-- The source and target of an oriented sentence are oriented. -/
theorem Orients.ends {v w : Word Unit} {f : Sentence Elbow v w} {x y : Word Point}
    {f' : Sentence SignedElbow x y} (h : Orients f f') : OrientsWord v x ∧ OrientsWord w y := by
  induction h with
  | ev h => exact ⟨.tensor (.of _) (.of _), .unit⟩
  | coev h => exact ⟨.unit, .tensor (.of _) (.of _)⟩
  | comp _ _ ihf ihg => exact ⟨ihf.1, ihg.2⟩
  | tensor _ _ ihf ihg => exact ⟨ihf.1.tensor ihg.1, ihf.2.tensor ihg.2⟩
  | _ => repeat' constructor
         all_goals assumption

/-- An orientation does not change the value of a word. -/
theorem OrientsWord.evalObj_eq {v : Word Unit} {x : Word Point} (h : OrientsWord v x) :
    (Free.universalModel (P := presentation)).evalObj v = forgetSigns.evalObj x := by
  induction h with
  | unit => rfl
  | of p => rfl
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ tensorObj ih₁ ih₂

/-- An orientation does not change the value of a sentence. -/
theorem Orients.evalHom_heq {v w : Word Unit} {f : Sentence Elbow v w} {x y : Word Point}
    {f' : Sentence SignedElbow x y} (h : Orients f f') :
    HEq ((Free.universalModel (P := presentation)).evalHom f) (forgetSigns.evalHom f') := by
  induction h with
  | ev h => rfl
  | coev h => rfl
  | comp hf hg ihf ihg =>
    exact comp_heq hf.ends.1.evalObj_eq hf.ends.2.evalObj_eq hg.ends.2.evalObj_eq ihf ihg
  | tensor hf hg ihf ihg =>
    exact tensorHom_heq hf.ends.1.evalObj_eq hf.ends.2.evalObj_eq hg.ends.1.evalObj_eq
      hg.ends.2.evalObj_eq ihf ihg
  | id h => exact congr_obj₁ (fun a : presentation.Free => 𝟙 a) h.evalObj_eq
  | idInv h => exact congr_obj₁ (fun a : presentation.Free => 𝟙 a) h.evalObj_eq
  | leftUnitor h =>
    exact congr_obj₁ (fun a : presentation.Free =>
      (SymmetricMonoidalBicategoryData.leftUnitor a).hom) h.evalObj_eq
  | leftUnitorInv h =>
    exact congr_obj₁ (fun a : presentation.Free =>
      (SymmetricMonoidalBicategoryData.leftUnitor a).inv) h.evalObj_eq
  | rightUnitor h =>
    exact congr_obj₁ (fun a : presentation.Free =>
      (SymmetricMonoidalBicategoryData.rightUnitor a).hom) h.evalObj_eq
  | rightUnitorInv h =>
    exact congr_obj₁ (fun a : presentation.Free =>
      (SymmetricMonoidalBicategoryData.rightUnitor a).inv) h.evalObj_eq
  | braiding hu hv =>
    exact congr_obj₂ (fun a b : presentation.Free =>
      SymmetricMonoidalBicategoryData.braiding a b) hu.evalObj_eq hv.evalObj_eq
  | braidingInv hu hv =>
    exact congr_obj₂ (fun a b : presentation.Free =>
      SymmetricMonoidalBicategoryData.braiding a b) hv.evalObj_eq hu.evalObj_eq
  | assoc hu hv hw =>
    exact congr_obj₃ (fun a b c : presentation.Free =>
      (SymmetricMonoidalBicategoryData.associator a b c).hom) hu.evalObj_eq hv.evalObj_eq
        hw.evalObj_eq
  | assocInv hu hv hw =>
    exact congr_obj₃ (fun a b c : presentation.Free =>
      (SymmetricMonoidalBicategoryData.associator a b c).inv) hu.evalObj_eq hv.evalObj_eq
        hw.evalObj_eq

end Canon.Bord2.Unoriented
