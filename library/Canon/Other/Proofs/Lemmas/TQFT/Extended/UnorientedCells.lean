import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented

/-!
# Values of the cells of the unoriented presentation

The elbow cells of an interpretation of the unoriented generators, and the values of the long
pastings of the relations in terms of them.

## Main definitions

* `Bord2.Unoriented.freeModel`, `Bord2.Unoriented.reflectedOf`, `Bord2.Unoriented.cellsOf`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalPresentation
  SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (J : computad.Interpretation M)

/-- An interpretation of the generators as a model of the presentation without relations. -/
abbrev freeModel : computad.freePresentation.Model M := ⟨J, fun h => h.elim⟩

/-- The reflected cusps of an interpretation. -/
abbrev reflectedOf : CellPair (zigzagSnd (J.hom Elbow.ev) (J.hom Elbow.coev)) (𝟙 (J.obj ())) :=
  let L := SymmetricMonoidalBicategoryData.leftUnitor (J.obj ())
  let R := SymmetricMonoidalBicategoryData.rightUnitor (J.obj ())
  let α := SymmetricMonoidalBicategoryData.associator (J.obj ()) (J.obj ()) (J.obj ())
  let c₂ := J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ())
  ⟨L.inv ◁ tensorHom₂ (J.hom₂ Cell.coevTwist) (𝟙 (𝟙 (J.obj ()))) ▷
        (α.hom ≫ tensorHom (𝟙 (J.obj ())) (J.hom Elbow.ev) ≫ R.inv) ≫
      L.inv ◁ tensorHom c₂ (𝟙 (J.obj ())) ◁ α.hom ◁
        tensorHom₂ (𝟙 (𝟙 (J.obj ()))) (J.hom₂ Cell.evTwist) ▷ R.inv ≫
      (zigzagFlip (J.hom Elbow.ev) (J.hom Elbow.coev)).hom ≫ J.hom₂ Cell.cuspDeath,
    J.hom₂ Cell.cuspBirth ≫ (zigzagFlip (J.hom Elbow.ev) (J.hom Elbow.coev)).inv ≫
      L.inv ◁ tensorHom c₂ (𝟙 (J.obj ())) ◁ α.hom ◁
        tensorHom₂ (𝟙 (𝟙 (J.obj ()))) (J.hom₂ Cell.evUntwist) ▷ R.inv ≫
      L.inv ◁ tensorHom₂ (J.hom₂ Cell.coevUntwist) (𝟙 (𝟙 (J.obj ()))) ▷
        (α.hom ≫ tensorHom (𝟙 (J.obj ())) (J.hom Elbow.ev) ≫ R.inv)⟩

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.

/-- The elbow cells of an interpretation. -/
abbrev cellsOf : ElbowCells (J.obj ()) (J.obj ()) (J.hom Elbow.ev) (J.hom Elbow.coev)
    (J.hom Elbow.ev) (J.hom Elbow.coev) where
  saddle := ⟨J.hom₂ Cell.saddle, J.hom₂ Cell.saddle'⟩
  saddle' := ⟨J.hom₂ Cell.saddle, J.hom₂ Cell.saddle'⟩
  cup := J.hom₂ Cell.cup
  cap := J.hom₂ Cell.cap
  cuspFst := ⟨J.hom₂ Cell.cuspDeath, J.hom₂ Cell.cuspBirth⟩
  cuspSnd := reflectedOf J
  cuspFst' := reflectedOf J
  cuspSnd' := ⟨J.hom₂ Cell.cuspDeath, J.hom₂ Cell.cuspBirth⟩
  cup' := J.hom₂ Cell.cup
  cap' := J.hom₂ Cell.cap

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_swallowtail :
    evalCell (freeModel J) cells.swallowtail = (cellsOf J).swallowtail := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_swallowtailEv :
    evalCell (freeModel J) cells.swallowtailEv = (cellsOf J).swallowtailEv := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCuspSaddle :
    evalCell (freeModel J) cells.flipCuspSaddle = (cellsOf J).flipCuspSaddle := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipSaddleCusp :
    evalCell (freeModel J) cells.flipSaddleCusp = (cellsOf J).flipSaddleCusp := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCuspSaddleRev :
    evalCell (freeModel J) cells.flipCuspSaddleRev = (cellsOf J).flipCuspSaddleRev := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipSaddleCuspRev :
    evalCell (freeModel J) cells.flipSaddleCuspRev = (cellsOf J).flipSaddleCuspRev := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCoevCuspSaddle :
    evalCell (freeModel J) cells.flipCoevCuspSaddle = (cellsOf J).flipCoevCuspSaddle := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCoevSaddleCusp :
    evalCell (freeModel J) cells.flipCoevSaddleCusp = (cellsOf J).flipCoevSaddleCusp := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCoevCuspSaddleRev :
    evalCell (freeModel J) cells.flipCoevCuspSaddleRev = (cellsOf J).flipCoevCuspSaddleRev := rfl

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
lemma eval_flipCoevSaddleCuspRev :
    evalCell (freeModel J) cells.flipCoevSaddleCuspRev = (cellsOf J).flipCoevSaddleCuspRev := rfl

end Canon.Bord2.Unoriented
