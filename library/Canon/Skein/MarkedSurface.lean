/-
Marked surfaces: surfaces with finitely many marked points on the boundary.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked surfaces

A marked surface, in the sense of Przytycki and Sikora and of Muller, is an oriented surface
together with a finite set of marked points on its boundary.  Surfaces are Hausdorff, second
countable smooth manifolds modelled on the closed half-plane, so that they may have a boundary.

## Main definitions

* `Skein.MarkedSurface F B`: the structure of a marked surface on the surface `F` with the set
  `B` of marked points.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **marked surface** `(F, B)`: an oriented surface `F`, with or without boundary, together
with a finite set `B` of points of the boundary of `F`, the marked points.  The surface `F` is a
Hausdorff, second countable smooth manifold modelled on the closed half-plane; its boundary may
be empty, and so may `B`.

See more: przytycki-sikora-skein-algebras-surfaces p.1
See more: muller-skein-cluster-marked-surfaces p.1
Convention: the surface is required neither to be connected, as Przytycki and Sikora ask, nor to be compact, as Muller asks. -/
structure MarkedSurface (F : Type*) [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) F
  /-- There are finitely many marked points. -/
  finite : B.Finite
  /-- The marked points lie on the boundary of the surface. -/
  subset_boundary : B ⊆ (𝓡∂ 2).boundary F

end Skein
