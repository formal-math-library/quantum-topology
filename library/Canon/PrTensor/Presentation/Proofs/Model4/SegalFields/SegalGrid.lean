import Canon.PrTensor.Presentation.Proofs.Model4.Colour.EdgeTuples
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.IconTuples
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.ObjectTuples
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalTranspose
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.EndsLift
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.PointsLift
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.VerticesLift
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.GlueFields
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.Assembly
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.NoColour

/-!
# The diagram of strings of grids of the model is a Segal grid

The strings of Morita grids with canonical unit data satisfy, in both directions of the grids, all
the hypotheses of the homotopical pipeline.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.isSegalGrid`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace moritaGridCondition

/-- With the second index fixed the strings of grids of the model form a Segal diagram. -/
theorem isSegalDiagram_atSecond (q : SimplexCategory) :
    ((moritaGridCondition k).stringDiagram.atSecond q).IsSegalDiagram where
  nonempty_iso_zero := nonempty_iso_zero_atSecond q
  exists_lift := (moritaGridCondition k).exists_lift_atSecond q
  exists_lift_vertices := exists_lift_vertices_atSecond q
  exists_lift_invertible := exists_lift_invertible_atSecond q
  exists_glue := exists_glue_atSecond q
  glue_hom_ext := glue_hom_ext_atSecond q
  exists_glue_hom := exists_glue_hom_atSecond q
  exists_glue_edge := exists_glue_edge_atSecond q
  exists_tuple := exists_tuple_atSecond q
  tuple_hom_bijective :=
    GridCondition.tuple_hom_bijective_atSecond (C := moritaGridCondition k) (fun h ↦ h.1) q
  exists_tuple_edge := exists_tuple_edge_atSecond q

/-- The strings of grids of the model satisfy the hypotheses of the pipeline. -/
theorem isSegalGrid : (moritaGridCondition k).stringDiagram.IsSegalGrid :=
  GridCondition.isSegalGrid_stringDiagram _
    (moritaGridCondition_transpose k) isSegalDiagram_atSecond

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
