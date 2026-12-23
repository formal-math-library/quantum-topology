import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Lift
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Balanced
import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage

/-!
# A lift read across the square

A lift of a balanced functor on the composites along `P`, restricted to pairs of cells composed
along `Q`, is that functor read on the composites of pairs along `P`. It so carries a balancing
over the pairs of the two boxes at the middle point of `P`, given by the associators along `P`.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.SquareLift.across`: the comparison on pairs.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.acrossBalancing`: the balancing it gives.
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
  {K : BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
    ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L}
  (S : A.SquareLift h h' g g' K)

/-- A lift on pairs composed along `Q` is the functor on the pairs composed along `P`. -/
def across :
    restrictBoth S.H ((A.vprod g g').pairs i j h) ((A.vprod g g').pairs j l h') ≅
      quadFunctor ((A.row p q g).balanced h h') ((A.row q r g').balanced h h') K.toFunctor :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => S.comparison x.1 y.1 x.2 y.2) fun {y y'} f => by
      have e := S.comparison_naturality (𝟙 x.1) f.1 (𝟙 x.2) f.2
      simp only [bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e
      simp only [Functor.map_comp] at e
      simp [quadFunctor, restrictBoth]
      exact (Category.assoc _ _ _).symm.trans e)
    fun {x x'} f => NatTrans.ext (funext fun y => by
      have e := S.comparison_naturality f.1 (𝟙 y.1) f.2 (𝟙 y.2)
      simp only [bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at e
      simp only [Functor.map_comp] at e
      simp [quadFunctor, restrictBoth]
      exact (Category.assoc _ _ _).symm.trans e)

/-- The balancing of a lift on pairs, over the pairs of the boxes at the middle point of `P`. -/
def acrossBalancing :
    Balancing (A.Cell j j le_rfl p q g × A.Cell j j le_rfl q r g')
      (restrictBoth S.H ((A.vprod g g').pairs i j h) ((A.vprod g g').pairs j l h')) :=
  transportBalancing
    (quadBalancing ((A.row p q g).balanced h h') ((A.row q r g').balanced h h') K.toFunctor)
    S.across

end BraidedDualizability.BrTensModel.Plane.SquareLift

end
