import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.MoritaStrings

/-!
# The vertices and edges of the model given by tensor categories and bimodules

In the diagram of strings of Morita diagrams a presentable tensor category is the constant string
at its collage on `[0]`, and a presentable bimodule category the constant string at its collage on
`[1]`, which starts and ends at the strings of the two tensor categories.

## Main definitions

* `BraidedDualizability.TensModel.TensorCat.moritaObj`: the vertex of a tensor category.
* `BraidedDualizability.TensModel.TensorCatBimodule.moritaEdge`: the edge of a bimodule category.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon LevelCondition

variable {k : Type u} [Field k]

/-- The object of a presentable tensor category. -/
def TensorCat.moritaObj (S : Canon.TensorCat.{u, u, u + 1} k) : (moritaStrings k).cat 1 0 0 :=
  constString
    (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S))

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k} (M : Canon.TensorCatBimodule S T)

/-- The diagram on an edge of a presentable bimodule category. -/
def moritaLevel : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofCollage (collage M) (isMoritaDiagram_collage M)

/-- The edge of a presentable bimodule category. -/
def moritaEdge : (moritaStrings k).cat 1 1 0 :=
  constString (moritaLevel M)

/-- The edge of a bimodule category begins at the object of its source. -/
theorem moritaEdge_source :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj (moritaEdge M) =
      TensorCat.moritaObj S :=
  (restrA_constString (SimplexCategory.δ (n := 0) 1) (moritaLevel M)).trans (congrArg constString
    (Subtype.ext
      ((LevelData.pullback_id_ofCollage (collage M) (SimplexCategory.δ 1).toOrderHom).trans
        (congrArg LevelData.ofCollage (collage_source M)))))

/-- The edge of a bimodule category ends at the object of its target. -/
theorem moritaEdge_target :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj (moritaEdge M) =
      TensorCat.moritaObj T :=
  (restrA_constString (SimplexCategory.δ (n := 0) 0) (moritaLevel M)).trans (congrArg constString
    (Subtype.ext
      ((LevelData.pullback_id_ofCollage (collage M) (SimplexCategory.δ 0).toOrderHom).trans
        (congrArg LevelData.ofCollage (collage_target M)))))

end TensorCatBimodule

end BraidedDualizability.TensModel

end
