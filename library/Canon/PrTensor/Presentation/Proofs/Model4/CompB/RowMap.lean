import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompatActions

/-!
# Rows of morphisms of centred collages

A morphism of centred collages gives on every cell a bimodule functor for the two acting
categories, with the comparisons of the images as lineators, and an icon a bimodule
transformation. So it gives morphisms of the rows, functorially.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.rowBimHom`: the bimodule functor on a cell.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.rowHom`: the morphism of rows.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.rowIcon`: the icon of rows of an icon.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- A comparison of a composite with a fixed first comparison passes through the second. -/
theorem pairMap_eq_mulLeft {B B' : Collage k Q} (F : CollageHom B B') {i j l : Q} (h : i ≤ j)
    (h' : j ≤ l) {X : B.Cell i j h} {Y : B.Cell j l h'} {X' : B'.Cell i j h} {Y' : B'.Cell j l h'}
    (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (F.app j l h').obj Y) :
    pairMap F h h' a b = B'.mulLeft h h' X' b ≫ pairMap F h h' a (𝟙 _) := by
  unfold pairMap
  rw [← B'.mulHom_id_left, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id]

/-- A comparison of a composite with a fixed second comparison passes through the first. -/
theorem pairMap_eq_mulRight {B B' : Collage k Q} (F : CollageHom B B') {i j l : Q} (h : i ≤ j)
    (h' : j ≤ l) {X : B.Cell i j h} {Y : B.Cell j l h'} {X' : B'.Cell i j h} {Y' : B'.Cell j l h'}
    (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (F.app j l h').obj Y) :
    pairMap F h h' a b = B'.mulRight h h' a Y' ≫ pairMap F h h' (𝟙 _) b := by
  unfold pairMap
  rw [← B'.mulHom_id_right, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id]

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

variable (M : CentredCollage k Q A.Obj A'.Obj) (p q : Q) (g : p ≤ q)

/-- The left action of the first category on a cell, through its central functor. -/
@[implicit_reducible]
def cellLeftAction : MonoidalLeftAction A.Obj (M.collage.Cell p q g) :=
  letI := M.collage.monoidal p
  letI := M.collage.leftAction p q g
  letI := M.left.objMonoidal p
  Canon.restrictLeftAction (M.left.obj p) (M.collage.Cell p q g)

/-- The right action of the second category on a cell, through its central functor. -/
@[implicit_reducible]
def cellRightAction : MonoidalRightAction A'.Obj (M.collage.Cell p q g) :=
  letI := M.collage.monoidal q
  letI := M.collage.rightAction p q g
  letI := M.right.objMonoidal q
  Canon.restrictRightAction (M.right.obj q) (M.collage.Cell p q g)

attribute [local instance] cellLeftAction cellRightAction

/-- A cell is a bimodule category of the two acting categories. -/
@[implicit_reducible]
def cellBimodule : BimoduleCategory k A.Obj A'.Obj (M.collage.Cell p q g) :=
  letI := M.collage.monoidal p
  letI := M.collage.monoidal q
  letI := M.collage.leftAction p q g
  letI := M.collage.rightAction p q g
  letI := M.collage.bimoduleCategory p q g
  letI := M.left.objMonoidal p
  letI := M.right.objMonoidal q
  BimoduleCategory.restrict (k := k) (M := M.collage.Cell p q g) (M.left.obj p)
    (M.right.obj q) ((M.left.cocontinuous p).isRightExactLinear k)
    ((M.right.cocontinuous q).isRightExactLinear k)

omit [MonoidalPreadditive A.Obj] [MonoidalLinear k A.Obj]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalPreadditive A'.Obj] [MonoidalLinear k A'.Obj]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)] in
/-- The actions on a cell are cocontinuous. -/
theorem cellCocontinuous :
    IsCocontinuousBimodule A.Obj A'.Obj (M.collage.Cell p q g) :=
  letI := M.collage.monoidal p
  letI := M.collage.monoidal q
  letI := M.collage.leftAction p q g
  letI := M.collage.rightAction p q g
  haveI := M.collage.isCocontinuousBimodule p q g
  letI := M.left.objMonoidal p
  letI := M.right.objMonoidal q
  haveI := (M.left.cocontinuous p).preservesColimits
  haveI := (M.right.cocontinuous q).preservesColimits
  IsCocontinuousBimodule.restrict (M := M.collage.Cell p q g) (M.left.obj p) (M.right.obj q)

attribute [local instance] cellBimodule cellCocontinuous

namespace Hom

variable {M} {N R : CentredCollage k Q A.Obj A'.Obj} (F : Hom M N)

/-- The left lineator of the functor on a cell. -/
@[implicit_reducible]
def cellLeftLinear : (F.hom.app p q g).LeftLinear A.Obj :=
  leftLinearOfIso (fun a X ↦ F.left.actLeft g a X)
    (fun f X ↦ F.left.actLeft_naturality_left g f X)
    (fun a _ _ f ↦ F.left.actLeft_naturality_right g a f)
    (fun a a' X ↦ (F.left.liesOver_actLeft_actLeft g a a' X).eq.symm.trans
      (congrArg (_ ≫ ·) (pairMap_eq_mulLeft _ _ _ _ _)))
    fun X ↦ (Category.comp_id _).symm.trans (F.left.liesOver_actLeft_unit g X).eq

/-- The right lineator of the functor on a cell. -/
@[implicit_reducible]
def cellRightLinear : (F.hom.app p q g).RightLinear A'.Obj :=
  rightLinearOfIso (fun X b ↦ F.right.actRight g X b)
    (fun X _ _ f ↦ F.right.actRight_naturality_right g X f)
    (fun f b ↦ F.right.actRight_naturality_left g f b)
    (fun X b b' ↦ (F.right.liesOver_actRight_actRight g X b b').eq.symm.trans
      (congrArg (_ ≫ ·) (pairMap_eq_mulRight _ _ _ _ _)))
    fun X ↦ (Category.comp_id _).symm.trans (F.right.liesOver_actRight_unit g X).eq

/-- The functor on a cell, as a bimodule functor of the two acting categories. -/
def rowBimHom : BimHom k A.Obj A'.Obj (M.collage.Cell p q g) (N.collage.Cell p q g) :=
  ⟨{ toFunctor := F.hom.app p q g
     rightExactLinear := (F.hom.cocontinuous p q g).isRightExactLinear k
     leftLinear := F.cellLeftLinear p q g
     rightLinear := F.cellRightLinear p q g
     μ_middle := fun a X b ↦ by
       refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
         (pairMap_eq_mulRight F.hom g le_rfl (F.left.actLeft g a X).hom
           (F.right.iso q b).hom).symm).trans ?_))
       exact (F.left.liesOver_actLeft_actRight g F.right a X b).eq.symm.trans
         (congrArg (_ ≫ ·) (pairMap_eq_mulLeft _ _ _ _ _)) }, F.hom.cocontinuous p q g⟩

/-- The morphism of rows. -/
def rowHom : CollageHom (M.row p q g) (N.row p q g) :=
  Collage.edgeMap (F.rowBimHom p q g)

variable {F} {G : Hom M N}

/-- The icon of rows of an icon. -/
def rowIcon (η : F ⟶ G) : F.rowHom p q g ⟶ G.rowHom p q g :=
  Collage.edgeIcon (F := F.rowBimHom p q g) (G := G.rowBimHom p q g)
    (ObjectProperty.homMk
      { toNatTrans := η.icon.app p q g
        left_comm := fun a X ↦ F.left.icon_actLeft G.left η.icon g a X (η.left_comm p a)
        right_comm := fun X b ↦ F.right.icon_actRight G.right η.icon g X b (η.right_comm q b) })

end Hom

end CentredCollage

end BraidedDualizability.BrTensModel

end
