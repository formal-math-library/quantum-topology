import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralFunctor

/-!
# The rows of a centred collage

Over two points of the preorder a cell of a centred collage is a bimodule category of the two
acting categories, through the functors of the central systems at the two points. Its collage on an
edge is the row of the plane of the centred collage. Exchanges along crossings give the interchange
of the two compositions at the boxes where one category acts.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.row`: the collage on an edge over two points.
* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange`: the interchange at the boxes
  where one category acts.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- The exchange of middle factors of a composite of four cells along an isomorphism. -/
def middleIso {B : Collage k Q} {a b c c' d e : Q} {hab : a ≤ b} {hbc : b ≤ c} {hcd : c ≤ d}
    {hbc' : b ≤ c'} {hc'd : c' ≤ d} {hde : d ≤ e} (U : B.Cell a b hab) {V : B.Cell b c hbc}
    {X : B.Cell c d hcd} {V' : B.Cell b c' hbc'} {X' : B.Cell c' d hc'd}
    (γ : B.mul hbc hcd V X ≅ B.mul hbc' hc'd V' X') (Z : B.Cell d e hde) :
    B.mul (hab.trans hbc) (hcd.trans hde) (B.mul hab hbc U V) (B.mul hcd hde X Z) ≅
      B.mul (hab.trans hbc') (hc'd.trans hde) (B.mul hab hbc' U V') (B.mul hc'd hde X' Z) :=
  B.assoc hab hbc (hcd.trans hde) U V _ ≪≫
    B.mulIso hab (hbc.trans (hcd.trans hde)) (Iso.refl U)
      ((B.assoc hbc hcd hde V X Z).symm ≪≫
        B.mulIso (hbc.trans hcd) hde γ (Iso.refl Z) ≪≫ B.assoc hbc' hc'd hde V' X' Z) ≪≫
      (B.assoc hab hbc' (hc'd.trans hde) U V' _).symm

/-- The exchange of cells is that of the bicategory of the collage. -/
theorem middleIso_hom {B : Collage k Q} {a b c c' d e : Q} {hab : a ≤ b} {hbc : b ≤ c}
    {hcd : c ≤ d} {hbc' : b ≤ c'} {hc'd : c' ≤ d} {hde : d ≤ e} (U : B.Cell a b hab)
    {V : B.Cell b c hbc} {X : B.Cell c d hcd} {V' : B.Cell b c' hbc'} {X' : B.Cell c' d hc'd}
    (γ : B.mul hbc hcd V X ≅ B.mul hbc' hc'd V' X') (Z : B.Cell d e hde) :
    (middleIso U γ Z).hom =
      middleExchange (B := CollagePoints B) (cellArrow U) (g := cellArrow V) (h := cellArrow X)
        (g' := cellArrow V') (h' := cellArrow X') γ.hom (cellArrow Z) := by
  simp only [middleIso, Iso.trans_hom, Iso.symm_hom, Collage.mulIso_hom, Iso.refl_hom,
    Collage.mulHom_id_left, Collage.mulHom_id_right]
  rfl

namespace CentralSystem

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B : Collage k Q} (S : CentralSystem B A br) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The interchange where the category acts on the left: a tensor product acting on a composite
of cells acts on the two factors, after the second object has crossed the first cell. -/
def leftExchange (a b : A) (X : B.Cell p q g) (Y : B.Cell q r g') :
    B.mul le_rfl (g.trans g') ((S.obj p).obj (a ⊗ b)) (B.mul g g' X Y) ≅
      B.mul g g' (B.mul le_rfl g ((S.obj p).obj a) X) (B.mul le_rfl g' ((S.obj q).obj b) Y) :=
  B.mulIso le_rfl (g.trans g') (S.μ p a b).symm (Iso.refl _) ≪≫
    middleIso ((S.obj p).obj a) (S.cross g b X) Y

/-- The interchange where the category acts on the right: a tensor product acting on a composite
of cells acts on the two factors, after the first object has crossed back the second cell. -/
def rightExchange (X : B.Cell p q g) (Y : B.Cell q r g') (a b : A) :
    B.mul (g.trans g') le_rfl (B.mul g g' X Y) ((S.obj r).obj (a ⊗ b)) ≅
      B.mul g g' (B.mul g le_rfl X ((S.obj q).obj a)) (B.mul g' le_rfl Y ((S.obj r).obj b)) :=
  B.mulIso (g.trans g') le_rfl (Iso.refl _) (S.μ r a b).symm ≪≫
    middleIso X (S.cross g' a Y).symm ((S.obj r).obj b)

end CentralSystem

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The row of a centred collage over two points: the cell as a bimodule category of the two
acting categories, as a collage on an edge. -/
def row (M : CentredCollage k Q A.Obj A'.Obj) (p q : Q) (g : p ≤ q) : Collage k (Fin 2) :=
  letI := M.collage.monoidal p
  letI := M.collage.monoidal q
  letI := M.collage.monoidalPreadditive p
  letI := M.collage.monoidalPreadditive q
  letI := M.collage.monoidalLinear p
  letI := M.collage.monoidalLinear q
  letI := M.collage.leftAction p q g
  letI := M.collage.rightAction p q g
  letI := M.collage.bimoduleCategory p q g
  haveI := M.collage.isCocontinuousBimodule p q g
  letI := M.left.objMonoidal p
  letI := M.right.objMonoidal q
  haveI := (M.left.cocontinuous p).preservesColimits
  haveI := (M.right.cocontinuous q).preservesColimits
  letI := Canon.restrictLeftAction (M.left.obj p) (M.collage.Cell p q g)
  letI := Canon.restrictRightAction (M.right.obj q) (M.collage.Cell p q g)
  letI := BimoduleCategory.restrict (k := k) (M := M.collage.Cell p q g) (M.left.obj p)
    (M.right.obj q) ((M.left.cocontinuous p).isRightExactLinear k)
    ((M.right.cocontinuous q).isRightExactLinear k)
  haveI := IsCocontinuousBimodule.restrict (M := M.collage.Cell p q g) (M.left.obj p)
    (M.right.obj q)
  Collage.edge A A' (M.collage.hom p q g)

variable (M : CentredCollage k Q A.Obj A'.Obj)

/-- Rows of a restriction are rows. -/
theorem row_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (p q : Q') (g : p ≤ q) :
    (M.restrict f).row p q g = M.row (f p) (f q) (f.monotone g) :=
  rfl

end CentredCollage

end BraidedDualizability.BrTensModel

end
