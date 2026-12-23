/-
Compact oriented surfaces of genus `g` with `n` boundary circles.
-/
import Canon.Surface.Basic
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Compact oriented surfaces with boundary

A compact oriented surface `Σ_{g,n}` is a connected compact surface of genus `g` whose boundary
consists of `n` circles, together with an orientation.  Here the surface is a smooth manifold `S`
modelled on the half-plane, so that it may have a boundary; that it is compact and connected, of
genus `g` and with `n` boundary circles is the predicate `Surface.IsOfType S g n 0`.

## Main definition

* `Surface.CompactOriented S g n`: the structure of a compact oriented surface of genus `g` with
  `n` boundary circles on the smooth surface `S`.
-/

open scoped Manifold ContDiff

namespace Surface

/-- The structure of a **compact oriented surface `Σ_{g,n}`** on a smooth manifold `S` modelled
on the half-plane: the surface `S` is compact and connected, its genus is `g`, its boundary has
`n` circles, and it carries an orientation.  The orientation is the only datum; a surface has
such a structure for at most one pair `(g, n)`.

See more: korinman-stated-skein-survey p.3
See more: habiro-claspers p.77
Convention: oriented means that an orientation is given, as in both references, not merely that one exists, so the two orientations give two structures; the surface is smooth and `n = 0` is allowed; connectedness, compactness, genus and boundary circles are read through `Surface.IsOfType S g n 0`. -/
structure CompactOriented (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (g n : ℕ) where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) S
  /-- The surface is compact and connected, of genus `g`, with `n` boundary circles. -/
  isOfType : IsOfType S g n 0

end Surface
