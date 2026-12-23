import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.Lemmas.TangleGeneral.BoxFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Higher.Proofs.SheetPatch
import Canon.TangleGeneral.Labels.Proofs.Framed

/-!
# The differential of sheets

The differential of a family of sheets along their coordinates, at each parameter.

## Main definitions

* `TangleGeneral.Higher.sheetVelocity φ q`: the differential along the coordinates.
-/

open Set Filter Function HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTangSimplex)
open TangleGeneral.Continuous (markProj)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The differential of sheets along the coordinates. -/
def sheetVelocity (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ _ _)

end TangleGeneral.Higher
