/-
Differentials of maps, acting on bundles of oriented frames.
-/
import Canon.Lemmas.Manifold.FramePush
import Canon.Published2.OrientedFrames.Principal

/-!
# Pushing oriented frames forward by the differential

Let `g` be a map between manifolds of equal dimension that preserves orientation. Applying its
differential to each vector of a positively oriented frame gives a positively oriented frame again.

## Main definitions

* `Published2.OrientedFrames.differential pres smooth dim`: the map that `g` induces between the
  bundles of oriented frames.
-/

open scoped Manifold
open Manifold Module

noncomputable section

namespace Published2
namespace OrientedFrames

-- The source manifold `X`, modelled on `V`.
variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B} {X : Type*}
  [TopologicalSpace X] [ChartedSpace B X]
  [IsManifold J 1 X]

-- The target manifold `Y`, modelled on `W`.
variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : Type*}
  [TopologicalSpace D] {K : ModelWithCorners ℝ W D} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace D Y]
  [IsManifold K 1 Y]

variable {ornX : Manifold.Orientation J X}
  {o' : Manifold.Orientation K Y}
  {g : X → Y}

/-- Let `X` and `Y` be oriented manifolds of the same dimension, and let `g : X → Y` be a
continuously differentiable map preserving the orientation. The **induced map of oriented frame
bundles** takes a frame `(v_0, …, v_{n-1})` at the point `x` of `X` to the frame
`(dg v_0, …, dg v_{n-1})` at the point `g x` of `Y`.

See more: standard textbooks -/
def differential
    (pres : ornX.Preserves o' g)
    (smooth : ContMDiff J K 1 g)
    (dim : finrank ℝ V = finrank ℝ W) :
    C(OrientedFrameBundle ornX, OrientedFrameBundle o') :=
  { toFun := fun p =>
      ⟨(g (projection ornX p),
          fun i => tangentMap J K g (p.1.2 (Fin.cast dim.symm i))),
        OrientedFrameBundle.isOrientedFrame_tangentMap pres dim p⟩
    continuous_toFun := by
      exact (OrientedFrameBundle.pushMap pres smooth dim).continuous }

end OrientedFrames
end Published2
