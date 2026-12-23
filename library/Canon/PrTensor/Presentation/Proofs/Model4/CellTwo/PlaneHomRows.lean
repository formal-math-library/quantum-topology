import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeEnds
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.ExchangeTransport
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CompatOfRightActions
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomInverse

/-!
# Rows of morphisms between the planes of centred collages

A morphism between the planes of two centred collages that is trivialised on the two sides gives
bimodule functors on the cells for the two acting categories.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.planeHomBimHom`: the bimodule functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

open Canon

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace CentredCollage

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj} (F : PlaneHom M.toPlane N.toPlane)

/-- The identity of the constant plane, between the first sides of the planes of two centred
collages. -/
def sourceIdentity (M N : CentredCollage k Q A.Obj A'.Obj) :
    PlaneHom (M.toPlane.restrict sourcePoint OrderHom.id)
      (N.toPlane.restrict sourcePoint OrderHom.id) :=
  PlaneHom.id (M.toPlane.restrict sourcePoint OrderHom.id)

/-- The identity of the constant plane, between the second sides of the planes of two centred
collages. -/
def targetIdentity (M N : CentredCollage k Q A.Obj A'.Obj) :
    PlaneHom (M.toPlane.restrict targetPoint OrderHom.id)
      (N.toPlane.restrict targetPoint OrderHom.id) :=
  PlaneHom.id (M.toPlane.restrict targetPoint OrderHom.id)

/-- A trivialisation of a morphism between planes of centred collages on the first side. -/
abbrev SourceTrivialisation :=
  sourceIdentity M N ≅ F.restrict sourcePoint OrderHom.id

/-- A trivialisation of a morphism between planes of centred collages on the second side. -/
abbrev TargetTrivialisation :=
  targetIdentity M N ≅ F.restrict targetPoint OrderHom.id

variable {F} (e₀ : SourceTrivialisation F) (e₁ : TargetTrivialisation F) {p q : Q} (g : p ≤ q)

/-- The trivialisation of a row at its source. -/
def rowSource : CollageHom.id (Collage.point A) ≅
    (F.row p q g).pullback (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  (PlaneHom.rowFunctor (A := M.toPlane.restrict sourcePoint OrderHom.id)
    (B := N.toPlane.restrict sourcePoint OrderHom.id) p q g).mapIso e₀

/-- The trivialisation of a row at its target. -/
def rowTarget : CollageHom.id (Collage.point A') ≅
    (F.row p q g).pullback (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
  (PlaneHom.rowFunctor (A := M.toPlane.restrict targetPoint OrderHom.id)
    (B := N.toPlane.restrict targetPoint OrderHom.id) p q g).mapIso e₁

attribute [local instance] cellLeftAction cellRightAction cellBimodule cellCocontinuous

/-- The bimodule functor on a cell of a morphism of planes trivialised on the sides. -/
def planeHomBimHom : BimHom k A.Obj A'.Obj (M.collage.Cell p q g) (N.collage.Cell p q g) :=
  Collage.toBimHom (F.row p q g) (rowSource e₀ g) (rowTarget e₁ g)

/-- Its comparison of the left actions. -/
def planeHomActLeft (a : A.Obj) (X : M.collage.Cell p q g) :
    N.collage.mul le_rfl g ((N.left.obj p).obj a) ((F.box g (i := 0) (j := 1) (by decide)).obj X) ≅
      (F.box g (i := 0) (j := 1) (by decide)).obj
        (M.collage.mul le_rfl g ((M.left.obj p).obj a) X) :=
  Collage.leftComparison (F.row p q g) (rowSource e₀ g) a X

/-- Its comparison of the right actions. -/
def planeHomActRight (X : M.collage.Cell p q g) (b : A'.Obj) :
    N.collage.mul g le_rfl ((F.box g (i := 0) (j := 1) (by decide)).obj X) ((N.right.obj q).obj b) ≅
      (F.box g (i := 0) (j := 1) (by decide)).obj
        (M.collage.mul g le_rfl X ((M.right.obj q).obj b)) :=
  Collage.rightComparison (F.row p q g) (rowTarget e₁ g) X b

/-- The morphism of the middle columns, as one of the collages. -/
abbrev planeHomMiddle (F : PlaneHom M.toPlane N.toPlane) : CollageHom M.collage N.collage :=
  F.col 0 1 (by decide)

/-- The comparisons of the left actions respect exchanges. -/
theorem planeHomActLeft_exchange {r : Q} (g' : q ≤ r) (a b : A.Obj)
    (X : M.collage.Cell p q g) (Y : M.collage.Cell q r g') :
    (N.left.leftExchange g g' a b (((planeHomMiddle F).app p q g).obj X)
          (((planeHomMiddle F).app q r g').obj Y)).hom ≫
        pairMap (planeHomMiddle F) g g' (planeHomActLeft e₀ g a X).hom
          (planeHomActLeft e₀ g' b Y).hom =
      (N.collage.mulLeft le_rfl (g.trans g') ((N.left.obj p).obj (a ⊗ b))
            ((planeHomMiddle F).μ g g' X Y).hom ≫
          (planeHomActLeft e₀ (g.trans g') (a ⊗ b) (M.collage.mul g g' X Y)).hom) ≫
        ((planeHomMiddle F).app p r (g.trans g')).map (M.left.leftExchange g g' a b X Y).hom := by
  have hs := e₀.hom.vμ_comm g g' (i := 0) (j := 0) le_rfl a b
  let ν : N.collage.mul g g' _ _ ⟶ _ := (F.vμ g g' (i := 0) (j := 1) (by decide)
    (M.collage.mul le_rfl g ((M.left.obj p).obj a) X)
    (M.collage.mul le_rfl g' ((M.left.obj q).obj b) Y)).hom
  let va : A.Obj := (F.box g (i := 0) (j := 0) le_rfl).obj a
  let vb : A.Obj := (F.box g' (i := 0) (j := 0) le_rfl).obj b
  let vc : A.Obj := (F.box (g.trans g') (i := 0) (j := 0) le_rfl).obj (a ⊗ b : A.Obj)
  let sa : a ⟶ va := ((rowSource e₀ g).hom.app 0 0 le_rfl).app a
  let sb : b ⟶ vb := ((rowSource e₀ g').hom.app 0 0 le_rfl).app b
  let sc : (a ⊗ b : A.Obj) ⟶ vc :=
    ((rowSource e₀ (g.trans g')).hom.app 0 0 le_rfl).app (a ⊗ b : A.Obj)
  let w : va ⊗ vb ⟶ vc := (F.vμ g g' (i := 0) (j := 0) le_rfl a b).hom
  have key := CentralSystem.leftExchange_square_map N.left sa sb w sc
    ((Category.id_comp _).symm.trans hs)
    ((F.row p q g).μ (i := 0) (j := 0) (l := 1) le_rfl (by decide) a X).hom
    ((F.row q r g').μ (i := 0) (j := 0) (l := 1) le_rfl (by decide) b Y).hom
    ν ((planeHomMiddle F).μ g g' X Y).hom
    (((F.row p r (g.trans g')).μ (i := 0) (j := 0) (l := 1) le_rfl (by decide) _ _).hom ≫
      ((planeHomMiddle F).app p r (g.trans g')).map (M.left.leftExchange g g' a b X Y).hom)
    (F.vμ_comp g g' (i := 0) (j := 0) (l := 1) le_rfl (by decide) a b X Y)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (key.trans ?_)
  · rfl
  · exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm |>.trans (Category.assoc _ _ _).symm

/-- The comparisons of the right actions respect exchanges. -/
theorem planeHomActRight_exchange {r : Q} (g' : q ≤ r) (X : M.collage.Cell p q g)
    (Y : M.collage.Cell q r g') (a b : A'.Obj) :
    (N.right.rightExchange g g' (((planeHomMiddle F).app p q g).obj X)
          (((planeHomMiddle F).app q r g').obj Y) a b).hom ≫
        pairMap (planeHomMiddle F) g g' (planeHomActRight e₁ g X a).hom
          (planeHomActRight e₁ g' Y b).hom =
      (N.collage.mulRight (g.trans g') le_rfl ((planeHomMiddle F).μ g g' X Y).hom
            ((N.right.obj r).obj (a ⊗ b)) ≫
          (planeHomActRight e₁ (g.trans g') (M.collage.mul g g' X Y) (a ⊗ b)).hom) ≫
        ((planeHomMiddle F).app p r (g.trans g')).map
          (M.right.rightExchange g g' X Y a b).hom := by
  have hs := e₁.hom.vμ_comm g g' (i := 0) (j := 0) le_rfl a b
  let ν : N.collage.mul g g' _ _ ⟶ _ := (F.vμ g g' (i := 0) (j := 1) (by decide)
    (M.collage.mul g le_rfl X ((M.right.obj q).obj a))
    (M.collage.mul g' le_rfl Y ((M.right.obj r).obj b))).hom
  let va : A'.Obj := (F.box g (i := 1) (j := 1) le_rfl).obj a
  let vb : A'.Obj := (F.box g' (i := 1) (j := 1) le_rfl).obj b
  let vc : A'.Obj := (F.box (g.trans g') (i := 1) (j := 1) le_rfl).obj (a ⊗ b : A'.Obj)
  let sa : a ⟶ va := ((rowTarget e₁ g).hom.app 0 0 le_rfl).app a
  let sb : b ⟶ vb := ((rowTarget e₁ g').hom.app 0 0 le_rfl).app b
  let sc : (a ⊗ b : A'.Obj) ⟶ vc :=
    ((rowTarget e₁ (g.trans g')).hom.app 0 0 le_rfl).app (a ⊗ b : A'.Obj)
  let w : va ⊗ vb ⟶ vc := (F.vμ g g' (i := 1) (j := 1) le_rfl a b).hom
  have key := CentralSystem.rightExchange_square_map N.right sa sb w sc
    ((Category.id_comp _).symm.trans hs)
    ((F.row p q g).μ (i := 0) (j := 1) (l := 1) (by decide) le_rfl X a).hom
    ((F.row q r g').μ (i := 0) (j := 1) (l := 1) (by decide) le_rfl Y b).hom
    ν ((planeHomMiddle F).μ g g' X Y).hom
    (((F.row p r (g.trans g')).μ (i := 0) (j := 1) (l := 1) (by decide) le_rfl _ _).hom ≫
      ((planeHomMiddle F).app p r (g.trans g')).map (M.right.rightExchange g g' X Y a b).hom)
    (F.vμ_comp g g' (i := 0) (j := 1) (l := 1) (by decide) le_rfl X Y a b)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (key.trans ?_)
  · rfl
  · exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm |>.trans (Category.assoc _ _ _).symm

/-- The comparisons of the left actions of a morphism of planes. -/
def planeHomLeft : CentralSystem.LeftComparisons (planeHomMiddle F) M.left N.left where
  act := planeHomActLeft e₀
  naturality_left g _ _ f X :=
    Functor.LaxLeftLinear.μₗ_naturality_left (planeHomBimHom e₀ e₁ g).obj.toFunctor f X
  naturality_right g a _ _ f :=
    Functor.LaxLeftLinear.μₗ_naturality_right (planeHomBimHom e₀ e₁ g).obj.toFunctor a f
  assoc g a a' X :=
    (Functor.LaxLeftLinear.μₗ_associativity
      (planeHomBimHom e₀ e₁ g).obj.toFunctor a a' X).symm.trans rfl
  unit g X := (Category.comp_id _).trans
    (Functor.LaxLeftLinear.μₗ_unitality (C := A.Obj) (planeHomBimHom e₀ e₁ g).obj.toFunctor X)
  exchange g g' := planeHomActLeft_exchange e₀ g g'

/-- The comparisons of the right actions of a morphism of planes. -/
def planeHomRight : CentralSystem.RightComparisons (planeHomMiddle F) M.right N.right where
  act := planeHomActRight e₁
  naturality_right g X _ _ f :=
    Functor.LaxRightLinear.μᵣ_naturality_right (planeHomBimHom e₀ e₁ g).obj.toFunctor X f
  naturality_left g _ _ f a :=
    Functor.LaxRightLinear.μᵣ_naturality_left (planeHomBimHom e₀ e₁ g).obj.toFunctor f a
  assoc g X a a' :=
    (Functor.LaxRightLinear.μᵣ_associativity
      (planeHomBimHom e₀ e₁ g).obj.toFunctor X a a').symm.trans rfl
  unit g X := (Category.comp_id _).trans
    (Functor.LaxRightLinear.μᵣ_unitality (C := A'.Obj) (planeHomBimHom e₀ e₁ g).obj.toFunctor X)
  exchange g g' := planeHomActRight_exchange e₁ g g'

/-- The morphism of centred collages of a morphism of planes trivialised on the two sides. -/
def ofPlaneHom : Hom M N where
  hom := planeHomMiddle F
  left := (planeHomLeft e₀ e₁).compat
  right := (planeHomRight e₀ e₁).compat

end CentredCollage

end BraidedDualizability.BrTensModel

end
