import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# Evaluation of pointed functors on framed tangles at the origin

The `(k+n)`-uple simplicial space of framed `n`-dimensional tangles of codimension `k` is
pointed by the empty tangles, and the origin of `ℝ^k` is a `k`-endomorphism of this base point:
a `k`-morphism all of whose faces are empty. A pointed functor to a higher category `C` with
chosen object `x` therefore sends the origin to a `k`-endomorphism of `x`. This file defines the
resulting map from the space of pointed functors to the space of `k`-endomorphisms of `x`.

## Main definitions

* `HigherTangle.evOrigin k n C x`: evaluation at the origin.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherCat

/-- Evaluation at the origin of `ℝ^k` of the pointed functors on the framed `n`-dimensional tangles
of codimension `k`. For a complete `C` it is a weak equivalence exactly if it is one for the
completed tangles: `HigherTangle.isWeakEquivalence_evOrigin_completion_iff`. The `k`-morphism
beneath the value of this map is the value of the pointed functor at the framed point `{0}`
(`TangleGeneral.evOrigin_comp_toCell`).

Convention: defines the map ev (Z ↦ η); being an equivalence, for C with adjoints, is a property claimed separately. C is any multisimplicial space. A pointed functor is a point of the homotopy fibre, over the constant map at x, of restriction to empty tangles; {0} is `Tang.point`. 

A functor `Z` from the `k`-fold delooping of the framed tangles, the `(k+n)`-uple simplicial space
`Tang 0 k n`, to `C` has two values of interest: the object of `C` that it takes on the base object,
and the value on the framed point `{0}` of `ℝ^k` of the functor that `Z` induces on `k`-fold loops,
a `k`-endomorphism of that object. The functors whose first value is `x` are the pointed maps, those
that are constant at `x` on the empty tangles up to a specified homotopy, and this map sends a
pointed map to its second value. It goes from the space of pointed maps from the framed tangles to
`C` to the space of `k`-endomorphisms of `x`. It restricts a homotopy coherent natural
transformation along the classifying map of the framed point `Tang.point 0 k n`, a map from the
`k`-cell to the framed tangles, and it restricts the path that witnesses pointedness along the
classifying map of the intervals of the framed point on the boundary of the `k`-cell; this is
possible because the framed point restricts on the boundary of the `k`-cell to empty tangles.

The map is defined for every `(k+n)`-uple simplicial space `C` and every object `x`: extracting
the value needs no property of `C`.

See more: lurie-classification-tft-cobordism-hypothesis p.107 -/
noncomputable def evOrigin (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    pointedMapSpace (Tang.empty 0 k n) C x ⟶ kEnd k C x :=
  pointedMapSpace.map
    (representableBoundaryι (cellIndex (k + n) k) ≫ representable.desc (Tang.pointIntervals k n))
    (representable.desc (Tang.point 0 k n))
    (Tang.cellBoundary_point 0 k n) C x

end HigherTangle
