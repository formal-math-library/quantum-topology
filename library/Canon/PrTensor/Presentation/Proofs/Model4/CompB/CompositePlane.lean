import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectCells
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneSides
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompositeCollage

/-!
# The plane of a composite of centered bimodule categories along a 1-morphism

A composite of centered bimodule categories along a 1-morphism is a plane on `[1] × [2]`: along
the second direction the collage of the composite, along the first the actions of the two braided
tensor categories. It is Morita, its faces in the second direction are the planes of the three
centered bimodule categories and its sides in the first are constant.

## Main definitions

* `BraidedDualizability.BrTensModel.compositePlane`: the plane of a composite.

## Main results

* `BraidedDualizability.BrTensModel.isMorita_compositePlane`: it is Morita.
* `BraidedDualizability.BrTensModel.compositePlane_first`,
  `BraidedDualizability.BrTensModel.compositePlane_second`,
  `BraidedDualizability.BrTensModel.compositePlane_composed`: its faces.
* `BraidedDualizability.BrTensModel.compositePlane_source`,
  `BraidedDualizability.BrTensModel.compositePlane_target`: its sides.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
  {Q : PrTensor.CenteredBimod C E} (c : PrTensor.CenteredBimod.Composite M N Q)

/-- The plane on `[1] × [2]` of a composite along a 1-morphism. -/
def compositePlane : Plane k (Fin 2) (Fin 3) :=
  (compositeCollage c).toPlane (A := TensorCat.code (tens A.toTensCat))
    (A' := TensorCat.code (tens B.toTensCat))

/-- The plane of a composite is Morita. -/
theorem isMorita_compositePlane : (compositePlane c).IsMorita :=
  (compositeCollage c).isMorita_toPlane (isMoritaDiagram_compositeCollage c)

/-- The first face of the plane of a composite. -/
theorem compositePlane_first :
    (compositePlane c).restrict OrderHom.id (SimplexCategory.δ (2 : Fin 3)).toOrderHom =
      (centeredCollage M).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)) :=
  ((compositeCollage c).toPlane_restrict _).symm.trans
    (congrArg CentredCollage.toPlane (compositeCollage_first c))

/-- The second face of the plane of a composite. -/
theorem compositePlane_second :
    (compositePlane c).restrict OrderHom.id (SimplexCategory.δ (0 : Fin 3)).toOrderHom =
      (centeredCollage N).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)) :=
  ((compositeCollage c).toPlane_restrict _).symm.trans
    (congrArg CentredCollage.toPlane (compositeCollage_second c))

/-- The composed face of the plane of a composite. -/
theorem compositePlane_composed :
    (compositePlane c).restrict OrderHom.id (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
      (centeredCollage Q).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)) :=
  ((compositeCollage c).toPlane_restrict _).symm.trans
    (congrArg CentredCollage.toPlane (compositeCollage_composed c))

/-- The plane of a composite begins at the constant plane of the first category. -/
theorem compositePlane_source :
    (compositePlane c).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id =
      objPlane A (Fin 3) :=
  (compositeCollage c).toPlane_source

/-- The plane of a composite ends at the constant plane of the second category. -/
theorem compositePlane_target :
    (compositePlane c).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id =
      objPlane B (Fin 3) :=
  (compositeCollage c).toPlane_target

end BraidedDualizability.BrTensModel

end
