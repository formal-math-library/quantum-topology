/-
Maps between oriented manifolds that keep the orientation at a given point. The notion is phrased
through the local degree, so no derivative is involved.
-/
import Canon.Manifold.Orientation
import Canon.Topology.OrientationPreserving
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Local degree and orientation at a point

A continuous map `g` between oriented manifolds of equal dimension keeps the orientation at a point
if it has local degree `+1` there. This makes sense even when `g` is not differentiable and has no
inverse.

## Contents

* `Published2.LocalDegree.PreservesOrientationAt a b g p`: the map `g` keeps the orientation at the
  interior point `p`, its source being oriented by `a` and its target by `b`.
-/

open scoped Manifold
open Module

namespace Published2.LocalDegree

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B]
  {J : ModelWithCorners ℝ V B} {X : Type*}
  [TopologicalSpace X]
  [ChartedSpace B X] [IsManifold J 1 X]

variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C : Type*}
  [TopologicalSpace C]
  {K : ModelWithCorners ℝ W C} {Y : Type*}
  [TopologicalSpace Y]
  [ChartedSpace C Y] [IsManifold K 1 Y]

/-- The map `g : X → Y` keeps the orientation at `p`, in the topological sense. The manifolds `X`
and `Y` have the same finite dimension and carry the orientations `a` and `b`. Three things are
required: `p` is an interior point of `X`, `g` is continuous at `p`, and `g` has local degree `+1`
at `p` with respect to `a` at `p` and `b` at `g p`.

The degree is read off in the preferred charts at `p` and `g p`. Some linear isomorphism `T` between
the tangent spaces at these two points must send `a` at `p` to `b` at `g p`, and following `g`, read
in the charts, by the inverse of `T` must give a self-map of the model vector space whose local
degree is one. It follows that `g` takes the value `g p` only at `p` within some neighbourhood of
`p`; still, `g` need be neither injective nor differentiable.

In the convention below, `M` is the source `X`, `f` is the map `g`, and `x` is the point `p`.

See more: standard textbooks
Convention: local degree one for maps of a vector space is `IsOrientationPreservingAt`, by a homotopy through maps without zeros; it is equivalent to carrying the local orientation class at `x` to that at `f x` in homology; at a boundary point of `M` no map preserves orientation. -/
def PreservesOrientationAt
    [FiniteDimensional ℝ V] (a : Manifold.Orientation J X) (b : Manifold.Orientation K Y)
    (g : X → Y)
    (p : X) : Prop :=
  J.IsInteriorPoint p ∧ ContinuousAt g p ∧
    ∃ T : TangentSpace J p ≃ₗ[ℝ] TangentSpace K (g p),
      _root_.Orientation.reindex ℝ (TangentSpace K (g p))
          (finCongr T.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ V)) T
            (a.toFun p)) = b.toFun (g p) ∧
        IsOrientationPreservingAt (fun v : V =>
          T.symm (writtenInExtChartAt J K p g v : W)) (extChartAt J p p)

end Published2.LocalDegree
