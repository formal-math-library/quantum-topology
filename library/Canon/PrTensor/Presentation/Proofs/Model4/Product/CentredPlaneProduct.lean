import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Product.BraidedPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneLaws
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneExchange

/-!
# The product of planes of centred collages

A product of centred collages along functors of pairs that are braided componentwise is a product
of their planes: on the boxes where an acting category occurs it is the product of constant
planes, on the others the product of the collages, and each law is that of the one or that of the
other.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredProduct.toPlaneProduct`: the product of planes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredProduct

variable {A A' AA C C' CC : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory AA.Obj] [BraidedCategory AA.Obj] [MonoidalPreadditive AA.Obj]
  [MonoidalLinear k AA.Obj] [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C'.Obj] [BraidedCategory C'.Obj] [MonoidalPreadditive C'.Obj]
  [MonoidalLinear k C'.Obj] [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory CC.Obj] [BraidedCategory CC.Obj] [MonoidalPreadditive CC.Obj]
  [MonoidalLinear k CC.Obj] [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {T : A.Obj × A'.Obj ⥤ AA.Obj} [T.Monoidal] {U : C.Obj × C'.Obj ⥤ CC.Obj} [U.Monoidal]
  {M : CentredCollage k Q A.Obj C.Obj} {M' : CentredCollage k Q A'.Obj C'.Obj}
  {MM : CentredCollage k Q AA.Obj CC.Obj}
  (P : CentredProduct T U M M' MM)

variable (hTb : TensorCat.IsProdBraided T) (hUb : TensorCat.IsProdBraided U)
  (hT : IsCocontinuousBilinear k (Functor.curry.obj T))
  (hU : IsCocontinuousBilinear k (Functor.curry.obj U))

/-- The product of the planes of a product of centred collages. -/
def toPlaneProduct : PlaneProduct M.toPlane M'.toPlane MM.toPlane where
  row := P.rowProduct hT hU
  vinterchange := fun {p q r} g g' {i j} h => P.vinterchange g g' h
  vunitIso := fun p {i j} h => P.vunitIso p h
  vinterchange_naturality {p q r} g g' {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (braidedPlaneProduct T hTb hT Q).vinterchange_naturality g g' (i := 0) (j := 0) le_rfl
    · exact P.product.interchange_naturality g g'
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_naturality g g' (i := 0) (j := 0) le_rfl
  vinterchange_assoc {p q r s} g g' g'' {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (braidedPlaneProduct T hTb hT Q).vinterchange_assoc g g' g'' (i := 0) (j := 0) le_rfl
    · exact P.product.interchange_assoc g g' g''
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_assoc g g' g'' (i := 0) (j := 0) le_rfl
  vinterchange_lu {p q} g {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · intro (X : A.Obj) (Y : A'.Obj)
      exact (Collage.pointProduct T hT).interchange_lu (i := 0) le_rfl X Y
    · exact P.product.interchange_lu g
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_lu g (i := 0) (j := 0) le_rfl
  vinterchange_ru {p q} g {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (braidedPlaneProduct T hTb hT Q).vinterchange_ru g (i := 0) (j := 0) le_rfl
    · exact P.product.interchange_ru g
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_ru g (i := 0) (j := 0) le_rfl
  vinterchange_comp {p q r} g g' {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (braidedPlaneProduct T hTb hT Q).vinterchange_comp g g' (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl
    · intro (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) Z W Z' W'
      exact P.left.leftExchange_cube g g' X X' Y Y' Z W Z' W'
    · intro X Y X' Y' (Z : C.Obj) (W : C'.Obj) (Z' : C.Obj) (W' : C'.Obj)
      exact P.right.rightExchange_cube g g' X Y X' Y' Z Z' W W'
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_comp g g' (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl
  vinterchange_unit {p q r} g g' i := by
    fin_cases i
    · exact (braidedPlaneProduct T hTb hT Q).vinterchange_unit g g' (0 : Fin 1)
    · exact (braidedPlaneProduct U hUb hU Q).vinterchange_unit g g' (0 : Fin 1)
  vunitIso_comp p {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (braidedPlaneProduct T hTb hT Q).vunitIso_comp p (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl
    · exact P.left.unitCell_left p
    · exact P.right.unitCell_right p
    · exact (braidedPlaneProduct U hUb hU Q).vunitIso_comp p (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl
  vunitIso_unit p i := by
    fin_cases i
    · exact (braidedPlaneProduct T hTb hT Q).vunitIso_unit p (0 : Fin 1)
    · exact (braidedPlaneProduct U hUb hU Q).vunitIso_unit p (0 : Fin 1)

end CentredProduct

end BraidedDualizability.BrTensModel

end
