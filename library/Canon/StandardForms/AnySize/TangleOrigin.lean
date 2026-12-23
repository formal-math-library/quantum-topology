import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# Evaluation at the origin of pointed functors on framed tangles, for targets of any size

The framed tangles are small, while the target of a pointed functor may lie in any universe `w`.
This file lifts the tangles to that universe, level by level, and gives the map from the space of
pointed functors out of them to the space of `k`-endomorphisms of the chosen object that evaluates
a functor at the origin of `ℝ^k`.

## Main definitions

* `StandardForms.AnySize.liftedEvOrigin k n C x`: evaluation at the lifted origin.
-/

universe w

open CategoryTheory Simplicial Opposite
open HigherBord HigherCat HigherTangle

namespace StandardForms.AnySize

/-- The classifying map of the lifted framed point restricts on the boundary of the `k`-cell to the
classifying map of its lifted intervals followed by the inclusion of the lifted empty tangles. -/
theorem cellBoundary_liftedPoint (k n : ℕ) :
    representableBoundaryι.{w} (cellIndex (k + n) k) ≫
        representable.desc (C := Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0})
          (ULift.up (Tang.point 0 k n)) =
      (representableBoundaryι.{w} (cellIndex (k + n) k) ≫
          representable.desc (C := IntN (k + n) ⋙ SSet.uliftFunctor.{w, 0})
            (ULift.up (Tang.pointIntervals k n))) ≫
        Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{w, 0} := by
  ext K L f
  exact congrArg ULift.up (congrArg (fun t => (t.app K).app L ⟨ULift.up f.1.down, f.2⟩)
    (Tang.cellBoundary_point 0 k n))

/-- Evaluation at the origin of `ℝ^k` of the pointed functors on the framed `n`-dimensional tangles
of codimension `k`, for a `(k+n)`-uple simplicial space `C` of any universe with a chosen object
`x`. The tangles are small, and they are lifted to the universe of `C` together with the inclusion
of the empty tangles, their base point. The map goes from the space of pointed functors, the maps
from the lifted tangles to `C` that are constant at `x` on the lifted empty tangles up to a
specified homotopy, to the space of `k`-endomorphisms of `x`, and it sends a functor to its value at
the lift of the framed point `{0}` of `ℝ^k`. That value is the restriction of the functor along the
map from the `k`-cell that classifies the framed point; on the boundary of the cell this map runs
through empty tangles, so there the homotopy joins the value to `x`.

No property of `C` enters. In the universe of the tangles this is `HigherTangle.evOrigin`, up to the
isomorphism of the tangles with their lift.

See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: the map ev alone (Z ↦ η, for Z with 1 = x), not the claim that it is an equivalence; C is any multisimplicial space of any universe, the small tangles lifted to it, uncompleted; a pointed functor is a point of the homotopy fibre of restriction to empty tangles; {0} is `Tang.point`. -/
noncomputable def liftedEvOrigin (k n : ℕ) (C : NUpleSimplicialSpace.{w} (k + n)) (x : C.Obj) :
    pointedMapSpace (Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{w, 0}) C x ⟶
      kEnd k C x :=
  pointedMapSpace.map
    (representableBoundaryι (cellIndex (k + n) k) ≫
      representable.desc (C := IntN (k + n) ⋙ SSet.uliftFunctor.{w, 0})
        (ULift.up (Tang.pointIntervals k n)))
    (representable.desc (C := Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0})
      (ULift.up (Tang.point 0 k n)))
    (cellBoundary_liftedPoint k n) C x

end StandardForms.AnySize
