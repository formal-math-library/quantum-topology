/-
Surfaces, possibly with boundary.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Surfaces

The surfaces `F` of Przytycki's theorems on skein modules of `I`-bundles: two-dimensional smooth
manifolds, with or without boundary, compact or not, connected or not, orientable or not.

## Main definition

* `FurtherTheory.IsSurface F`: the space `F`, charted over the closed half-plane, is a surface.
-/

open scoped Manifold ContDiff

namespace FurtherTheory

/-- A *surface* is a smooth manifold of dimension two, possibly with boundary: a Hausdorff,
second countable topological space `F` with an atlas of charts to open subsets of the closed
half-plane `{x ∈ ℝ² | 0 ≤ x 0}` whose changes of coordinates are smooth up to the edge of the
half-plane.  Its boundary is `(𝓡∂ 2).boundary F`, which may be empty: the points that the charts
take to the edge of the half-plane (`Checks.NeatCurve.isBoundaryPoint_iff_chart_apply_zero`).  A
surface may be non-compact, disconnected, empty or non-orientable; it carries no orientation and has
no corners.  A space is a surface for some charts exactly when it is one in the textbook form, with
charts in the plane or in a half-plane (`Checks.SmoothAtlas.exists_isSurface_iff`).

See more: standard textbooks
Convention: a surface has no corners: its charts take values in the closed half-plane, not in the quadrant, as is standard for smooth surfaces with or without boundary; it is smooth and second countable; compactness, connectedness and orientability are not assumed. -/
class IsSurface (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] : Prop
    extends T2Space F, SecondCountableTopology F, IsManifold (𝓡∂ 2) ∞ F

end FurtherTheory
