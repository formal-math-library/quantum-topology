import Canon.TangleGeneral.Assembly.Proofs.RegularOrigin
import Canon.TangleGeneral.Assembly.Proofs.RegularReading
import Canon.TangleGeneral.Descent.Proofs.ConstantSimplices
import Canon.TangleGeneral.Descent.Proofs.LabelsDescent
import Canon.TangleGeneral.Descent.Proofs.ReadingInvariance
import Canon.TangleGeneral.Descent.Proofs.SectionsExcisive
import Canon.TangleGeneral.Descent.Proofs.TruncatedBase
import Canon.TangleGeneral.Local.Proofs.Replacement
import Canon.TangleGeneral.Targets.Proofs.Locality

/-!
# Reading theories in the truncation of a target on the labels

For a Segal space with Kan levels both the theories in the truncation of its replacement and the
sections of their values are excisive on the labels of slices, and reading is a weak equivalence
on a point over every plane.  So reading on the labels of slices is a weak equivalence.

## Main results

* `TangleGeneral.isWeakEquivalence_reading_truncatedBase`.
* `TangleGeneral.isWeakEquivalence_reading_originPlanes`.
-/

open CategoryTheory Opposite HigherCat
open TangleGeneral.Slices (labelPlane)

noncomputable section

namespace TangleGeneral

variable {e n : ℕ} {C : Local.Diagram (e + n + 1)} (hC : ∀ K, SSet.KanComplex (C.obj K))
  (hS : IsNFoldSegal C) (x : NUpleSimplicialSpace.Obj C)

include hC hS

/-- **Reading on the labels of slices in the truncation is a weak equivalence.** -/
theorem isWeakEquivalence_reading_truncatedBase :
    HigherCat.IsWeakEquivalence (Descent.reading (truncatedBase C x) (labelPlane 0 e n)) := by
  have hZ := (Local.isTarget_replacement hS.1 hC).appendZero
  refine Descent.isWeakEquivalence_reading_slicedPlane _
    (Descent.isExcisive_theoriesPresheaf_truncated _ hC hS x)
    (Descent.isExcisive_valueSections_of_isTarget _ _ hZ) fun U _ ↦ ?_
  have := Descent.fibration_proj 0 (truncatedBase C x) hZ
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Descent.isWeakEquivalence_reading_of_contractible _ hZ.fibrant _ fun _ ↦
      Descent.isWeakEquivalence_reading_point _ _ hZ)

/-- **Reading at the label of the origin is a weak equivalence.** -/
theorem isWeakEquivalence_reading_originPlanes :
    Canon.IsWeakEquivalence (Descent.reading (truncatedBase C x) (originPlanes e n)) :=
  Descent.isWeakEquivalence_reading_point _ _ (Local.isTarget_replacement hS.1 hC).appendZero

end TangleGeneral
