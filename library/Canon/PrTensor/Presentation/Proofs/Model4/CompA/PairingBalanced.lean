import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangle
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMap

/-!
# The triangles of a pairing

Over two points the product of a pairing is a balanced bimodule functor of the cells for the three
acting categories. Its collage on three points is the row of the plane of the pairing.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.balancedFunctor`: the balanced functor.
* `BraidedDualizability.BrTensModel.CentredPairing.triangle`: its collage on three points.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

namespace CentredPairing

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
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z) (p q : Q) (g : p ≤ q)

/-- The product over two points as a balanced bimodule functor. -/
def balancedFunctor : BimoduleBalancedFunctor k A₁.Obj A₂.Obj A₃.Obj (X.collage.Cell p q g)
    (Y.collage.Cell p q g) (Z.collage.Cell p q g) where
  toFunctor := T.prod.functor p q g
  rightExactLinear_left m := (T.prod.cocontinuous_left p q g m).isRightExactLinear k
  rightExactLinear_right n := (T.prod.cocontinuous_right p q g n).isRightExactLinear k
  balance := T.balance g
  balance_naturality_left {m m'} f c n := by
    have e := T.balance_naturality g f (𝟙 c) (𝟙 n)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  balance_naturality_middle m c c' f n := by
    have e := T.balance_naturality g (𝟙 m) f (𝟙 n)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  balance_naturality_right m c n n' f := by
    have e := T.balance_naturality g (𝟙 m) (𝟙 c) f
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  pentagon m b b' n := by
    have e := T.balance_assoc g m b b' n
    rw [← T.prod.map_app] at e
    change _ ≫ ((T.prod.functor p q g).obj m).map
        (Y.collage.mulRight le_rfl g (Y.left.μ p b b').inv n ≫
        (Y.collage.assoc le_rfl le_rfl g _ _ n).hom) =
      ((T.prod.functor p q g).map (X.collage.mulLeft g le_rfl m (X.right.μ q b b').inv ≫
        (X.collage.assoc g le_rfl le_rfl m _ _).inv)).app n ≫ _
    rw [← cancel_epi (((T.prod.functor p q g).map ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
      X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom)).app n), reassoc_of% e]
    have hX : ((T.prod.functor p q g).map ((X.collage.assoc g le_rfl le_rfl m _ _).hom ≫
          X.collage.mulLeft g le_rfl m (X.right.μ q b b').hom)).app n ≫
        ((T.prod.functor p q g).map (X.collage.mulLeft g le_rfl m (X.right.μ q b b').inv ≫
          (X.collage.assoc g le_rfl le_rfl m _ _).inv)).app n = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp]
      simp [Collage.mulLeft, ← Functor.map_comp_assoc]
    have hY : ((Y.collage.assoc le_rfl le_rfl g _ _ n).inv ≫
          Y.collage.mulRight le_rfl g (Y.left.μ p b b').hom n) ≫
        Y.collage.mulRight le_rfl g (Y.left.μ p b b').inv n ≫
          (Y.collage.assoc le_rfl le_rfl g _ _ n).hom = 𝟙 _ := by
      simp [Collage.mulRight, ← NatTrans.comp_app_assoc]
    simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
    rw [← Functor.map_comp, hY, CategoryTheory.Functor.map_id, Category.comp_id]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) hX.symm)
  triangle m n := by
    have e := T.balance_unit g m n
    change _ ≫ ((T.prod.functor p q g).obj m).map
        (Y.collage.mulRight le_rfl g (Y.left.ε p).inv n ≫
        (Y.collage.lu g n).hom) =
      ((T.prod.functor p q g).map (X.collage.mulLeft g le_rfl m (X.right.ε q).inv ≫
        (X.collage.ru g m).hom)).app n
    rw [← T.prod.map_app] at e
    rw [← cancel_epi (((T.prod.functor p q g).map ((X.collage.ru g m).inv ≫
      X.collage.mulLeft g le_rfl m (X.right.ε q).hom)).app n), reassoc_of% e]
    simp [CollageProduct.map, Collage.mulLeft, Collage.mulRight, bimap, ← Functor.map_comp,
      ← NatTrans.comp_app]
  leftIso := T.outerLeft g
  rightIso := T.outerRight g
  leftIso_naturality_left {a a'} f m n := by
    have e := T.outerLeft_naturality g f (𝟙 m) (𝟙 n)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  leftIso_naturality_middle a {m m'} f n := by
    have e := T.outerLeft_naturality g (𝟙 a) f (𝟙 n)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  leftIso_naturality_right a m {n n'} f := by
    have e := T.outerLeft_naturality g (𝟙 a) (𝟙 m) f
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  rightIso_naturality_left {m m'} f n c := by
    have e := T.outerRight_naturality g f (𝟙 n) (𝟙 c)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  rightIso_naturality_middle m {n n'} f c := by
    have e := T.outerRight_naturality g (𝟙 m) f (𝟙 c)
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  rightIso_naturality_right m n {c c'} f := by
    have e := T.outerRight_naturality g (𝟙 m) (𝟙 n) f
    simp [CollageProduct.map, Collage.mulHom, Collage.mulLeft, Collage.mulRight, bimap] at e
    exact e
  leftIso_assoc a a' m n := by
    have e := T.outerLeft_assoc g a a' m n
    change _ ≫ ((T.prod.functor p q g).map
        (X.collage.mulRight le_rfl g (X.left.μ p a a').inv m ≫
        (X.collage.assoc le_rfl le_rfl g _ _ m).hom)).app n =
      (Z.collage.mulRight le_rfl g (Z.left.μ p a a').inv _ ≫
        (Z.collage.assoc le_rfl le_rfl g _ _ _).hom) ≫
        Z.collage.mulLeft le_rfl g _ (T.outerLeft g a' m n).hom ≫ _
    rw [← cancel_epi (Z.collage.mulRight le_rfl g (Z.left.μ p a a').hom (T.prod.obj g m n)),
      reassoc_of% e]
    simp [CollageProduct.map, Collage.mulLeft, Collage.mulRight, bimap, ← Functor.map_comp,
      ← NatTrans.comp_app, ← NatTrans.comp_app_assoc]
    rfl
  leftIso_unit m n := by
    have e := T.outerLeft_unit g m n
    change _ ≫ ((T.prod.functor p q g).map (X.collage.mulRight le_rfl g (X.left.ε p).inv m ≫
        (X.collage.lu g m).hom)).app n =
      Z.collage.mulRight le_rfl g (Z.left.ε p).inv _ ≫ (Z.collage.lu g _).hom
    rw [← cancel_epi (Z.collage.mulRight le_rfl g (Z.left.ε p).hom (T.prod.obj g m n)),
      reassoc_of% e]
    simp [CollageProduct.map, Collage.mulRight, bimap, ← Functor.map_comp,
      ← NatTrans.comp_app, ← Functor.map_comp_assoc]
  rightIso_assoc m n c c' := by
    have e := T.outerRight_assoc g m n c c'
    change _ ≫ ((T.prod.functor p q g).obj m).map
        (Y.collage.mulLeft g le_rfl n (Y.right.μ q c c').inv ≫
        (Y.collage.assoc g le_rfl le_rfl n _ _).inv) =
      (Z.collage.mulLeft g le_rfl _ (Z.right.μ q c c').inv ≫
        (Z.collage.assoc g le_rfl le_rfl _ _ _).inv) ≫
        Z.collage.mulRight g le_rfl (T.outerRight g m n c).hom _ ≫ _
    rw [← cancel_epi (Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (Z.right.μ q c c').hom),
      reassoc_of% e]
    simp [CollageProduct.map, Collage.mulLeft, Collage.mulRight, bimap, ← Functor.map_comp,
      ← Functor.map_comp_assoc]
    rfl
  rightIso_unit m n := by
    have e := T.outerRight_unit g m n
    change _ ≫ ((T.prod.functor p q g).obj m).map
        (Y.collage.mulLeft g le_rfl n (Y.right.ε q).inv ≫
        (Y.collage.ru g n).hom) =
      Z.collage.mulLeft g le_rfl _ (Z.right.ε q).inv ≫ (Z.collage.ru g _).hom
    rw [← cancel_epi (Z.collage.mulLeft g le_rfl (T.prod.obj g m n) (Z.right.ε q).hom),
      reassoc_of% e]
    simp [CollageProduct.map, Collage.mulLeft, bimap, ← Functor.map_comp,
      ← NatTrans.comp_app, ← Functor.map_comp_assoc]
  leftIso_balance a m b n := by
    have e := T.outerLeft_balance g a m b n
    rw [← T.prod.map_app] at e
    exact e
  rightIso_balance m b n c := by
    have e := T.outerRight_balance g m b n c
    simp [CollageProduct.map, bimap] at e
    exact e
  leftIso_rightIso a m n c := T.outerLeft_outerRight g a m n c

/-- The collage on three points of the product over two points. -/
def triangle : Collage k (Fin 3) :=
  Collage.composite A₁ A₂ A₃ (X.collage.hom p q g) (Y.collage.hom p q g) (Z.collage.hom p q g)
    (T.balancedFunctor p q g)
    ⟨fun m ↦ T.prod.cocontinuous_left p q g m, fun n ↦ T.prod.cocontinuous_right p q g n⟩

end CentredPairing

end BraidedDualizability.BrTensModel

end
