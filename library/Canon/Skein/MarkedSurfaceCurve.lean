import Canon.Skein.MarkedSurface
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Curves in a marked surface

A curve in a marked surface `(Σ, M)` is an immersion of a compact connected one-dimensional
manifold, which may have boundary points, such that exactly the boundary points of the source
go to marked points. There are two kinds of curves: arcs, whose source has end points, and
loops, whose source has none.

## Main definition

* `Skein.MarkedSurface.IsCurve S J x`: the map `x : C → F` is a curve in the marked surface `S`
  on `(F, B)`, where `C` is a manifold over the one-dimensional model `J`.
-/

open scoped Manifold ContDiff

namespace Skein.MarkedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- A **curve** in the marked surface `(F, B)`: an immersion `x : C → F` of a compact connected
one-dimensional manifold `C`, with or without boundary, which sends every boundary point of `C`
to a marked point and no interior point of `C` to a marked point.

Here `C` is a compact connected Hausdorff smooth manifold over a model `J` whose vector space has
dimension one, for instance an interval over the half-line or a circle over the line, and an
immersion is a smooth map whose differential is injective at every point. The curve is an **arc**
when `C` has boundary points: these are its end points, and they go to marked points. It is a
**loop** when `C` has no boundary point, and then it does not meet the marked points at all.
Curves are not oriented, and they may cross themselves.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the marked surface is a `Skein.MarkedSurface`, which need not be compact or connected; the source asks for a compact surface. The condition does not depend on the orientation of the surface. -/
def IsCurve (_S : MarkedSurface F B) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {C : Type*} [TopologicalSpace C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H C] [IsManifold J ∞ C]
    (x : C → F) : Prop :=
  Module.finrank ℝ E = 1 ∧ ContMDiff J (𝓡∂ 2) ∞ x ∧
    (∀ c, Function.Injective (mfderiv J (𝓡∂ 2) x c)) ∧
    (∀ c ∈ J.boundary C, x c ∈ B) ∧ ∀ c ∈ J.interior C, x c ∉ B

end Skein.MarkedSurface
