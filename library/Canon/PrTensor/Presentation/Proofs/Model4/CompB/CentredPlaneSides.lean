import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlane

/-!
# The sides of the plane of a centred collage

Over the two vertices of the edge the plane of a centred collage is the constant plane of one of
the two acting categories.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.toPlane_source`,
  `BraidedDualizability.BrTensModel.CentredCollage.toPlane_target`: the two sides.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- The plane of a centred collage begins at the constant plane of the first category. -/
theorem toPlane_source :
    M.toPlane.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id =
      braidedPlane A Q :=
  rfl

/-- The plane of a centred collage ends at the constant plane of the second category. -/
theorem toPlane_target :
    M.toPlane.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id =
      braidedPlane A' Q :=
  rfl

end CentredCollage

end BraidedDualizability.BrTensModel

end
