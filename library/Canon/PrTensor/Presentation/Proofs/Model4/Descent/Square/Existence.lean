import Canon.PrTensor.Presentation.Proofs.Model4.Core.Transpose
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Lift
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Product

/-!
# Existence of lifts across a square

Composition along `P` is a product of the columns, so lifts of balanced functors across a square of
a plane exist as soon as the two short composites along `Q` are relative products, and composing a
cocontinuous linear functor after composition along `Q` gives a lift.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_squareLift`: lifts exist.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.postcomp`: lifts of postcomposites.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon (BalancedFunctor IsCocontinuousBilinear IsCocontinuousLinear CocontinuousLinearFunctor)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.Plane

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)
  {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

variable {A h h' g g'} in
/-- A lift through the product of columns is a lift across the square. -/
def SquareLift.ofProduct
    {K : BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
      ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L}
    (S : BrTensModel.SquareLift (A.colProd h h') g g' K) : A.SquareLift h h' g g' K where
  H := S.functor
  bilinear := S.cocontinuous
  comparison m m' n n' := (S.e.app (m, m')).app (n, n')
  comparison_naturality {m₁ m₂} f₁ {m₁' m₂'} f₁' {n₁ n₂} f₂ {n₁' n₂'} f₂' := by
    have e₁ : (S.functor.map (((A.vprod g g').functor i j h).map f₁ |>.app n₁)).app
          (A.vmul g g' h' m₁' n₁') ≫
        (S.functor.obj (A.vmul g g' h m₂ n₁)).map
          ((((A.vprod g g').functor j l h').map f₁').app n₁') ≫
        (S.e.hom.app (m₂, m₂')).app (n₁, n₁') =
      (S.e.hom.app (m₁, m₁')).app (n₁, n₁') ≫ (K.toFunctor.map
        ((((A.row p q g).comp h h').map f₁).app m₁' ≫
          (((A.row p q g).comp h h').obj m₂).map f₁')).app ((A.row q r g').mul h h' n₁ n₁') := by
      have e := congr_app (S.e.hom.naturality
        ((f₁, f₁') : ((m₁, m₁') : A.Cell i j h p q g × A.Cell j l h' p q g) ⟶ (m₂, m₂')))
          (n₁, n₁')
      exact (Category.assoc _ _ _).symm.trans e
    have e₂ : (S.functor.map (((A.vprod g g').functor i j h).obj m₂ |>.map f₂)).app
          (A.vmul g g' h' m₂' n₁') ≫
        (S.functor.obj (A.vmul g g' h m₂ n₂)).map
          ((((A.vprod g g').functor j l h').obj m₂').map f₂') ≫
        (S.e.hom.app (m₂, m₂')).app (n₂, n₂') =
      (S.e.hom.app (m₂, m₂')).app (n₁, n₁') ≫
        (K.toFunctor.obj ((A.row p q g).mul h h' m₂ m₂')).map
        ((((A.row q r g').comp h h').map f₂).app n₁' ≫
          (((A.row q r g').comp h h').obj n₂).map f₂') := by
      have e := (S.e.hom.app (m₂, m₂')).naturality
        ((f₂, f₂') : ((n₁, n₁') : A.Cell i j h q r g' × A.Cell j l h' q r g') ⟶ (n₂, n₂'))
      exact (Category.assoc _ _ _).symm.trans e
    change (bimap S.functor ((((A.vprod g g').functor i j h).map f₁).app n₁ ≫
          (((A.vprod g g').functor i j h).obj m₂).map f₂)
        ((((A.vprod g g').functor j l h').map f₁').app n₁' ≫
          (((A.vprod g g').functor j l h').obj m₂').map f₂')) ≫ _ = _
    refine ((congrArg (· ≫ _) (bimap_comp S.functor _ _ _ _).symm).trans
      (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans e₂)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans e₁)).trans ?_
    exact Category.assoc _ _ _
  comparison_balance m c n m' c' n' := S.commutes (m, m') (c, c') (n, n') |>.trans (by
    change (S.e.hom.app _).app _ ≫ (K.toFunctor.map _).app _ ≫ _ ≫ (K.toFunctor.obj _).map _ = _
    erw [Transpose.bimap_id_right, Transpose.bimap_id_left]
    rfl)

/-- If the two short composites along `Q` are relative products, every balanced functor that is
cocontinuous linear in each variable has a lift across the square. -/
theorem exists_squareLift [IsLocallyPresentable.{u} L]
    (hA : ((A.col i j h).balanced g g').IsBalancedDeligneKellyProduct)
    (hB : ((A.col j l h').balanced g g').IsBalancedDeligneKellyProduct)
    (K : BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
      ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L)
    (hK : IsCocontinuousBilinear k K.toFunctor) : Nonempty (A.SquareLift h h' g g' K) :=
  (BrTensModel.exists_squareLift (A.colProd h h') g g' hA hB K hK).map SquareLift.ofProduct

/-- Composition along `Q` followed by a cocontinuous linear functor. -/
abbrev postcompBalanced
    (T : CocontinuousLinearFunctor k ((A.col i l (h.trans h')).Cell p r (g.trans g')) L) :=
  BrTensModel.SquareLift.postcompBalanced (g := g) (g' := g') T

variable {A h h' g g'} in
/-- Composition along `P` followed by a cocontinuous linear functor lifts composition along `Q`
followed by it. -/
def SquareLift.postcomp
    (T : CocontinuousLinearFunctor k ((A.col i l (h.trans h')).Cell p r (g.trans g')) L) :
    A.SquareLift h h' g g' (A.postcompBalanced h h' g g' T) :=
  SquareLift.ofProduct (BrTensModel.SquareLift.postcomp (Φ := A.colProd h h') T)

end BraidedDualizability.BrTensModel.Plane

end
