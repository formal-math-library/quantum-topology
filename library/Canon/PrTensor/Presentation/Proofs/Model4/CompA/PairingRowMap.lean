import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangleHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingBalanced
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingHomRow

/-!
# Morphisms of the triangles of pairings

Over two points a morphism of pairings is a square between the balanced functors of the two
pairings, and an icon a transformation of such squares. So it gives a morphism of the triangles,
and an icon an icon of these.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.cellSquare`: the square over two points.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.rowHom`: the morphism of triangles.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.rowIcon`: the icon of triangles.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X X' : CentredCollage k Q A₁.Obj A₂.Obj} {Y Y' : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z Z' : CentredCollage k Q A₁.Obj A₃.Obj}
  {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'}

namespace CentredPairing.Hom

variable (F : Hom T T') (p q : Q) (g : p ≤ q)

/-- The comparison of products over two points is a square of balanced functors. -/
def cellSquare :
    BimoduleBalancedFunctor.Square (T.balancedFunctor p q g) (T'.balancedFunctor p q g)
      (F.fst.rowBimHom p q g).obj (F.snd.rowBimHom p q g).obj
      (F.target.rowBimHom p q g).obj where
  iso m n := (F.prod.iso g m n).symm
  naturality_left {m m'} f n := by
    have e := F.prod.iso_naturality g f (𝟙 n)
    rw [CategoryTheory.Functor.map_id, ← T'.prod.map_app, ← T.prod.map_app] at e
    exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 e.symm))
  naturality_right m {n n'} f := by
    have e := F.prod.iso_naturality g (𝟙 m) f
    simp only [CollageProduct.map, TensModel.bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at e
    exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 e.symm))
  balance m b n := by
    have e := (F.liesOver_balance g (𝟙 ((F.fst.hom.app p q g).obj m))
      (𝟙 ((F.snd.hom.app p q g).obj n)) b).eq
    simp only [prodMap, CollageProduct.map, TensModel.bimap, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id, Category.assoc] at e
    refine (Iso.eq_inv_comp _).2 ?_
    refine (Iso.eq_inv_comp (((T'.prod.functor p q g).mapIso (F.fst.right.actRight g m b)).app
      ((F.snd.hom.app p q g).obj n))).2 ?_
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm)).trans ((Iso.comp_inv_eq _).2 ?_)
    exact e.symm.trans (Category.assoc _ _ _).symm
  leftAction a m n := by
    have e := (F.liesOver_outerLeft g (𝟙 ((F.fst.hom.app p q g).obj m))
      (𝟙 ((F.snd.hom.app p q g).obj n)) a).eq
    rw [prodMap_id, pairMap_eq_mulLeft F.target.hom] at e
    simp only [prodMap, ← T'.prod.map_app] at e
    refine (Iso.eq_inv_comp (((Z'.collage.comp le_rfl g).obj _).mapIso (F.prod.iso g m n))).2 ?_
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm)).trans ((Iso.comp_inv_eq _).2 ?_)
    exact (Category.assoc _ _ _).symm.trans (e.symm.trans (Category.assoc _ _ _).symm)
  rightAction m n c := by
    have e := (F.liesOver_outerRight g (𝟙 ((F.fst.hom.app p q g).obj m))
      (𝟙 ((F.snd.hom.app p q g).obj n)) c).eq
    rw [prodMap_id, pairMap_eq_mulRight F.target.hom] at e
    simp only [prodMap, CollageProduct.map, TensModel.bimap, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at e
    refine (Iso.eq_inv_comp (((Z'.collage.comp g le_rfl).mapIso (F.prod.iso g m n)).app _)).2 ?_
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm)).trans ((Iso.comp_inv_eq _).2 ?_)
    exact (Category.assoc _ _ _).symm.trans (e.symm.trans (Category.assoc _ _ _).symm)

/-- The morphism of triangles over two points. -/
def rowHom : CollageHom (T.triangle p q g) (T'.triangle p q g) :=
  Collage.compositeMap (F.cellSquare p q g)

variable {F} {G : Hom T T'}

/-- The icon of triangles of an icon. -/
def rowIcon (η : F ⟶ G) : F.rowHom p q g ⟶ G.rowHom p q g :=
  Collage.compositeIcon (s := F.cellSquare p q g) (s₁ := G.cellSquare p q g)
    (η := ObjectProperty.homMk
      { toNatTrans := η.fst.icon.app p q g
        left_comm := fun a m ↦
          F.fst.left.icon_actLeft G.fst.left η.fst.icon g a m (η.fst.left_comm p a)
        right_comm := fun m b ↦
          F.fst.right.icon_actRight G.fst.right η.fst.icon g m b (η.fst.right_comm q b) })
    (θ := ObjectProperty.homMk
      { toNatTrans := η.snd.icon.app p q g
        left_comm := fun b n ↦
          F.snd.left.icon_actLeft G.snd.left η.snd.icon g b n (η.snd.left_comm p b)
        right_comm := fun n c ↦
          F.snd.right.icon_actRight G.snd.right η.snd.icon g n c (η.snd.right_comm q c) })
    (ζ := ObjectProperty.homMk
      { toNatTrans := η.target.icon.app p q g
        left_comm := fun a r ↦
          F.target.left.icon_actLeft G.target.left η.target.icon g a r (η.target.left_comm p a)
        right_comm := fun r c ↦
          F.target.right.icon_actRight G.target.right η.target.icon g r c
            (η.target.right_comm q c) })
    fun m n ↦ by
      have e := η.comm g m n
      simp only [CollageProduct.map, TensModel.bimap] at e
      exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq _).2 e.symm))

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
