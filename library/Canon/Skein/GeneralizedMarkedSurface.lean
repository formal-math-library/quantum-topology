/-
Generalized marked surfaces: compact connected oriented surfaces with finitely many marked points.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Generalized marked surfaces

A pointed surface is an oriented surface together with a finite set of marked points, which may
lie in the interior of the surface or on its boundary.  A generalized marked surface is a pointed
surface that is compact and connected; when all marked points lie on the boundary it is a marked
surface.  Links and arcs only need the pointed surface, so they also make sense on models such as
the closed half-plane.  Surfaces are Hausdorff, second countable smooth manifolds modelled on the
closed half-plane, so that they may have a boundary.

## Main definitions

* `Skein.PointedSurface F`: an orientation of the surface `F` and a finite set of its points.
* `Skein.GeneralizedMarkedSurface F`: a pointed surface that is compact and connected.
* `Skein.GeneralizedMarkedSurface.IsMarkedSurface S`: all marked points of `S` lie on the
  boundary.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **pointed surface**: an oriented surface, with or without boundary, with finitely many
marked points anywhere on it.  Neither compactness nor connectedness is asked, so that local
models qualify; `Skein.GeneralizedMarkedSurface` asks for both.

See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.23
See more: le-quantum-teichmuller-trace-map p.7
Convention: a sound generalisation of the generalized marked surface of the page: compact and connected are left out, so that local models such as the half-plane qualify; `Skein.GeneralizedMarkedSurface` adds the two laws and is the page's notion, tested to be exactly a pointed surface on a compact connected surface. -/
structure PointedSurface (F : Type*) [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) F
  /-- The finite set of marked points. -/
  marked : Finset F

/-- Every marked point of the pointed surface lies on the boundary. -/
def PointedSurface.IsMarkedOnBoundary {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (S : PointedSurface F) : Prop :=
  ∀ p ∈ S.marked, p ∈ (𝓡∂ 2).boundary F

/-- A **generalized marked surface** `(Σ, P)`: a compact connected oriented surface `Σ`, with or
without boundary, together with a finite set `P` of points of `Σ`, the marked points.  A marked
point may lie in the interior of `Σ` or on its boundary; the boundary may be empty, and so may
`P`.

See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.23
See more: le-quantum-teichmuller-trace-map p.7
Convention: the surface is a Hausdorff, second countable smooth manifold modelled on the closed half-plane, without corners. -/
structure GeneralizedMarkedSurface (F : Type*) [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] extends PointedSurface F where
  /-- The surface is compact. -/
  compactSpace : CompactSpace F
  /-- The surface is connected. -/
  connectedSpace : ConnectedSpace F

/-- A generalized marked surface `(Σ, P)` is a **marked surface** when the whole of `P` is
contained in the boundary of `Σ`.

See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.23 -/
def GeneralizedMarkedSurface.IsMarkedSurface {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (S : GeneralizedMarkedSurface F) : Prop :=
  S.IsMarkedOnBoundary

end Skein
