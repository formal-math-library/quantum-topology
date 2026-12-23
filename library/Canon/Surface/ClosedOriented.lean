/-
Closed oriented surfaces of genus `g`.
-/
import Canon.Surface.Basic
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed oriented surfaces

A closed oriented surface of genus `g` is a compact connected surface without boundary, of genus
`g`, together with an orientation.  Here the surface is a smooth manifold `S` modelled on the
plane, so it has no boundary; that it is compact, connected and of genus `g` is the predicate
`Surface.IsOfType S g 0 0`; and the orientation is a `Manifold.Orientation`.

## Main definition

* `Surface.ClosedOriented S g`: the structure of a closed oriented surface of genus `g` on the
  smooth surface `S`.
-/

open scoped Manifold ContDiff

namespace Surface

/-- The structure of a **closed oriented surface of genus `g`** on a smooth manifold `S` modelled
on the plane: the surface `S` is compact, connected, without boundary and of genus `g`, and it
carries an orientation.  The orientation is the only datum; a surface has such a structure for at
most one `g`.

See more: marche-santharoubane-asymptotics p.2
See more: marche-santharoubane-asymptotics p.4
Convention: the surface is smooth, and the genus `g` is a parameter: a closed surface of genus `g` is a space homeomorphic to the standard closed orientable surface of genus `g`, which is `Surface.IsOfType S g 0 0`. -/
structure ClosedOriented (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] (g : ℕ) where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡 2) S
  /-- The surface is closed, connected and of genus `g`. -/
  isOfType : IsOfType S g 0 0

end Surface
