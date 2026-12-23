import Canon.PrTensor.Presentation.Proofs.Model.BimoduleCode
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeHom
import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita

/-!
# Collages of presentable tensor categories and bimodules

The code of a tensor category is a collage on `[0]` and the code of a bimodule category is one on
`[1]` between those of the two tensor categories. Cocontinuous bimodule functors and their
transformations give morphisms and icons of these collages which are identities at both vertices.

## Main definitions

* `BraidedDualizability.TensModel.TensorCat.collage`: the collage of a tensor category.
* `BraidedDualizability.TensModel.TensorCatBimodule.collage`: the collage of a bimodule category.
* `BraidedDualizability.TensModel.TensorCatBimodule.collageMap`: bimodule functors on collages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k]

/-- The collage on `[0]` of a presentable tensor category. -/
def TensorCat.collage (S : Canon.TensorCat.{u, u, u + 1} k) : CollageData k ⦋0⦌ :=
  Collage.point (TensorCat.code S)

/-- The collage of a tensor category is a diagram of the Morita 3-category. -/
theorem TensorCat.isMoritaDiagram_collage (S : Canon.TensorCat.{u, u, u + 1} k) :
    (TensorCat.collage S).IsMoritaDiagram :=
  Collage.isMoritaDiagram_point (TensorCat.code S)

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k} (M : Canon.TensorCatBimodule S T)

/-- The collage on `[1]` of a presentable bimodule category. -/
def collage : CollageData k ⦋1⦌ :=
  Collage.edge (TensorCat.code S) (TensorCat.code T) (code M)

/-- The collage of a bimodule category is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_collage : (collage M).IsMoritaDiagram :=
  Collage.isMoritaDiagram_edge (TensorCat.code S) (TensorCat.code T) (code M)

/-- The collage of a bimodule category begins at that of its source. -/
theorem collage_source : (collage M).pullback (SimplexCategory.δ 1) = TensorCat.collage S := by
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The collage of a bimodule category ends at that of its target. -/
theorem collage_target : (collage M).pullback (SimplexCategory.δ 0) = TensorCat.collage T := by
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- Cocontinuous bimodule functors and their transformations as morphisms and icons of
collages. -/
def collageMap (N : Canon.TensorCatBimodule S T) :
    BimHom k S.carrier T.carrier M.carrier N.carrier ⥤ CollageHom (collage M) (collage N) :=
  codeMap M N ⋙ Collage.edgeFunctor (TensorCat.code S) (TensorCat.code T) (code M) (code N)

/-- The morphism of a bimodule functor is the identity at the source. -/
theorem collageMap_source (N : Canon.TensorCatBimodule S T)
    (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    HEq (((collageMap M N).obj F).pullback (SimplexCategory.δ 1))
      (CollageHom.id (TensorCat.collage S)) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact heq_of_eq (Collage.edgeMap_pullback_source ((codeMap M N).obj F))

/-- The morphism of a bimodule functor is the identity at the target. -/
theorem collageMap_target (N : Canon.TensorCatBimodule S T)
    (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    HEq (((collageMap M N).obj F).pullback (SimplexCategory.δ 0))
      (CollageHom.id (TensorCat.collage T)) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact heq_of_eq (Collage.edgeMap_pullback_target ((codeMap M N).obj F))

end TensorCatBimodule

end BraidedDualizability.TensModel

end
