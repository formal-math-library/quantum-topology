import Canon.TangleGeneral.Assembly.Proofs.RegularFibre
import Canon.TangleGeneral.Assembly.Proofs.StepLabelPart

/-!
# The fibre at the origin of values over a part of the labels

Values over a part of the regular labels have at a vertex over the label of the origin the fibre
of all values there, so the value at this vertex of the section over the part of a theory is its
restriction to the label of the origin, read in this fibre.

## Main definitions

* `TangleGeneral.partToFibre C x j o ho`: theories at the origin, in the fibre of the part.

## Main results

* `TangleGeneral.Glued.sectionSpaceRestrict_eval_eq`: values of pulled back sections.
* `TangleGeneral.partReading_sectionEval`, `TangleGeneral.isWeakEquivalence_partToFibre`.
-/

open CategoryTheory Simplicial Opposite Limits
open TangleGeneral.Slices (SlicedLabel labelPlane)

noncomputable section

namespace TangleGeneral.Glued

variable {W W' S T : SSet.{0}} {π : W ⟶ T} {π' : W' ⟶ S} {b : W' ⟶ W} {a : S ⟶ T}

/-- The value of a pulled back section at a vertex, from that at its image. -/
theorem sectionSpaceRestrict_eval_eq (sq : IsPullback π' b a π) (y : S _⦋0⦌) {v : T _⦋0⦌}
    (h : a.app _ y = v) :
    haveI := isIso_fibreMap sq y
    sectionSpaceRestrict sq ≫ sectionEval π' y =
      sectionEval π v ≫ (pullback.congrHom rfl (congrArg SSet.const h.symm)).hom ≫
        inv (fibreMap sq y) := by
  have := isIso_fibreMap sq y
  subst h
  rw [← Category.assoc, IsIso.eq_comp_inv, Category.assoc, sectionSpaceRestrict_eval,
    pullback.congrHom_hom]
  simp

end TangleGeneral.Glued

namespace TangleGeneral

variable {k n : ℕ} (C : Local.Diagram (k + n + 1)) (x : HigherCat.NUpleSimplicialSpace.Obj C)
  {L : SSet.{0}} (j : L ⟶ Descent.singularSpace (SlicedLabel 0 k n)) (o : L _⦋0⦌)
  (ho : j.app _ o = originVertex k n)

/-- Theories at the origin, in the fibre of the values over a part. -/
def partToFibre : Descent.theories (truncatedBase C x) (originPlanes k n) ⟶
    pullback (partValues (truncatedBase C x) (labelPlane 0 k n) j)
      (SSet.const (X := Δ[0]) o) :=
  haveI := Glued.isIso_fibreMap
    (isPullback_partValues (truncatedBase C x) (labelPlane 0 k n) j) o
  regularToFibre C x ≫ (pullback.congrHom rfl (congrArg SSet.const ho.symm)).hom ≫
    inv (Glued.fibreMap (isPullback_partValues (truncatedBase C x) (labelPlane 0 k n) j) o)

/-- **The value at the origin of the section over a part** is that of the restricted theory. -/
theorem partReading_sectionEval :
    partReading (truncatedBase C x) (labelPlane 0 k n) j ≫ Glued.sectionEval _ o =
      regularToPoint C x ≫ partToFibre C x j o ho :=
  (Category.assoc _ _ _).trans ((congrArg (Descent.reading _ _ ≫ ·)
    (Glued.sectionSpaceRestrict_eval_eq _ o ho)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (regularReading_sectionEval C x)).trans (Category.assoc _ _ _))))

/-- It is a weak equivalence when the reading at the point is one. -/
theorem isWeakEquivalence_partToFibre
    (h : Canon.IsWeakEquivalence (Descent.reading (truncatedBase C x) (originPlanes k n))) :
    Canon.IsWeakEquivalence (partToFibre C x j o ho) :=
  haveI := Glued.isIso_fibreMap
    (isPullback_partValues (truncatedBase C x) (labelPlane 0 k n) j) o
  (isWeakEquivalence_regularToFibre C x h).comp (.of_isIso _)

end TangleGeneral
