import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Stellar
import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedCells

/-!
# The cusp and twists of a model of the unoriented presentation

In a model of the presentation of unoriented 2-dimensional bordisms in the Morita bicategory the
cusp and the symmetry cells are isomorphisms satisfying the swallowtails, so that the value at the
point has a stellar structure.
-/

universe u

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory Alg2 SymmetricMonoidalComputad SymmetricMonoidalPresentation
  SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] (J : Unoriented.presentation.Model (Alg2 k))

/-- A generating relation holds in a model. -/
lemma evalCell_eq_of_relation {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Relation η θ) :
    evalCell (freeModel J.toInterpretation) η = evalCell (freeModel J.toInterpretation) θ := by
  induction η using Quotient.inductionOn with | _ η => ?_
  induction θ using Quotient.inductionOn with | _ θ => ?_
  exact J.rel h

/-- The cusp of a model. -/
noncomputable abbrev cuspOf :
    zigzagFst (J.hom Elbow.ev) (J.hom Elbow.coev) ≅ 𝟙 (J.obj ()) where
  hom := J.hom₂ Cell.cuspDeath
  inv := J.hom₂ Cell.cuspBirth
  hom_inv_id := evalCell_eq_of_relation J .cuspInversion
  inv_hom_id := evalCell_eq_of_relation J .cuspInversion'

/-- The symmetry cell of the evaluation of a model. -/
noncomputable abbrev evTwistOf :
    J.hom Elbow.ev ≅ braiding (J.obj ()) (J.obj ()) ≫ J.hom Elbow.ev where
  hom := J.hom₂ Cell.evTwist
  inv := J.hom₂ Cell.evUntwist
  hom_inv_id := evalCell_eq_of_relation J .evTwistUntwist
  inv_hom_id := evalCell_eq_of_relation J .evUntwistTwist

/-- The symmetry cell of the coevaluation of a model. -/
noncomputable abbrev coevTwistOf :
    J.hom Elbow.coev ≅ J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ()) where
  hom := J.hom₂ Cell.coevTwist
  inv := J.hom₂ Cell.coevUntwist
  hom_inv_id := evalCell_eq_of_relation J .coevTwistUntwist
  inv_hom_id := evalCell_eq_of_relation J .coevUntwistTwist

/-- The reflected cusp of a model twists both elbows and turns the zigzag. -/
lemma reflectedOf_hom_eq :
    (reflectedOf J.toInterpretation).hom =
      (turnedZigzagIso (evTwistOf J) (coevTwistOf J)).hom ≫ (cuspOf J).hom := by
  simp only [Iso.trans_hom, Category.assoc]
  rfl

/-- The reflected cusp of a model is born as a cusp and turned. -/
lemma reflectedOf_inv_eq :
    (reflectedOf J.toInterpretation).inv =
      (cuspOf J).inv ≫ (turnedZigzagIso (evTwistOf J) (coevTwistOf J)).inv := by
  simp only [Iso.trans_inv, Category.assoc]
  rfl

set_option maxHeartbeats 1000000 in
-- The values of the relations have to be unfolded.
/-- The cusp and twists of a model. -/
noncomputable def elbowCusp : ElbowCusp (J.hom Elbow.ev) (J.hom Elbow.coev) where
  cusp := cuspOf J
  evTwist := evTwistOf J
  coevTwist := coevTwistOf J
  evTwist_twice := evalCell_eq_of_relation J .evTwistTwice
  coevTwist_twice := evalCell_eq_of_relation J .coevTwistTwice
  swallowtail := by
    refine Eq.trans ?_ ((eval_swallowtail J.toInterpretation).symm.trans
      (evalCell_eq_of_relation J .swallowtail))
    unfold swallowtailRest
    rw [← reflectedOf_hom_eq]
  swallowtailEv := by
    refine Eq.trans ?_ ((eval_swallowtailEv J.toInterpretation).symm.trans
      (evalCell_eq_of_relation J .swallowtailEv))
    unfold swallowtailEvRest
    rw [← reflectedOf_hom_eq]

end Canon.Bord2.Unoriented
