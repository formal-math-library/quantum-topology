import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Across
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Match

/-!
# Balanced lifts match

A lift across a square with a balancing over the box at the middle point of `P` that restricts on
pairs to the one read across the square matches the lifted functor.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.SquareLift.pairsIso`: the comparison as an isomorphism.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.toMatch`: the match of a balanced lift.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon (BalancedFunctor IsCocontinuousBilinear IsCocontinuousLinear Balancing restrictBoth)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.Plane.SquareLift

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : Plane k P Q}
  {i j l : P} {h : i ≤ j} {h' : j ≤ l} {p q r : Q} {g : p ≤ q} {g' : q ≤ r}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {K : A.RowsFunctor h h' g g' L} (S : A.SquareLift h h' g g' K)

/-- The functor on products is its lift on quadruples. -/
def pairsIso :
    restrictBoth K.toFunctor ((A.colProd h h').pairs p q g) ((A.colProd h h').pairs q r g') ≅
      quadFunctor ((A.col i j h).balanced g g') ((A.col j l h').balanced g g') S.H :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => (S.comparison x.1 x.2 y.1 y.2).symm) fun {y y'} f => by
      have e := S.comparison_naturality (𝟙 x.1) (𝟙 x.2) f.1 f.2
      dsimp only [CollageProduct.map] at e
      erw [Transpose.bimap_id_left,
        Transpose.bimap_id_left, Collage.mulHom_id, Transpose.bimap_id_left] at e
      exact Transpose.inv_square (S.comparison x.1 x.2 y.1 y.2) (S.comparison x.1 x.2 y'.1 y'.2) e)
    fun {x x'} f => NatTrans.ext (funext fun y => by
      have e := S.comparison_naturality f.1 f.2 (𝟙 y.1) (𝟙 y.2)
      dsimp only [CollageProduct.map] at e
      erw [Transpose.bimap_id_right,
        Transpose.bimap_id_right, Collage.mulHom_id, Transpose.bimap_id_right] at e
      exact Transpose.inv_square (S.comparison x.1 x.2 y.1 y.2) (S.comparison x'.1 x'.2 y.1 y.2) e)

/-- The comparison commutes with the balancings of the short composites along `Q`. -/
theorem pairsIso_commutes :
    (TensModel.balancing ((A.colProd h h').baseActions g g') K).Commutes
      (quadBalancing ((A.col i j h).balanced g g') ((A.col j l h').balanced g g') S.H)
      fun x y => (S.pairsIso.hom.app x).app y := fun x c y => by
  have e := S.comparison_balance x.1 c.1 y.1 x.2 c.2 y.2
  erw [Transpose.bimap_id_right, Transpose.bimap_id_left] at e
  exact Transpose.inv_square (S.comparison (A.vmul g le_rfl h x.1 c.1)
      (A.vmul g le_rfl h' x.2 c.2) y.1 y.2)
    (S.comparison x.1 x.2 (A.vmul le_rfl g' h c.1 y.1) (A.vmul le_rfl g' h' c.2 y.2)) e

/-- A balanced functor isomorphic to a lift whose balancing on pairs is the one read across the
square matches the lifted functor. -/
def toMatch (H : A.ColsFunctor h h' g g' L) (φ : H.toFunctor ≅ S.H)
    (hφ : (TensModel.balancing ((A.vprod g g').baseActions h h') H).Commutes S.acrossBalancing
      fun x y => (φ.hom.app (((A.vprod g g').pairs i j h).obj x)).app
        (((A.vprod g g').pairs j l h').obj y)) :
    A.Match h h' g g' K H where
  iso := S.pairsIso ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
    ((Functor.whiskeringRight _ _ L).mapIso (Functor.uncurry.mapIso φ.symm)))
  commutes_col := commutes_comp S.pairsIso_commutes (commutes_quadMap _ _ φ.inv)
  commutes_row := fun x c y => by
    have hq := commutes_comp (h := hφ) (t := Functor.whiskerLeft _ (Functor.whiskerRight φ.hom _))
      (t' := S.across.hom) (β'' := quadBalancing ((A.row p q g).balanced h h')
        ((A.row q r g').balanced h h') K.toFunctor) fun x c y => by
      change (((S.across.app _).app y).hom ≫ _ ≫ ((S.across.app x).app _).inv) ≫ _ = _
      simp
    refine Eq.trans ?_ ((hq x c y).trans ?_) <;> rfl

end BraidedDualizability.BrTensModel.Plane.SquareLift

end
