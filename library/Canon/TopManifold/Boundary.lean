/-
The boundary of a topological manifold, after Friedl–Nagel–Orson–Powell, Chapter 2.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The boundary of a topological manifold

The boundary is intrinsic to the topology of the space `X`: a chart is any homeomorphism from an
open subset of `X` onto an open subset of the closed half-space, not a member of a chosen atlas.
Mathlib's half-space `EuclideanHalfSpace n` is cut out by the coordinate of index `0`, so the
bounding hyperplane is `{y | y 0 = 0}`.

## Main definitions

* `TopManifold.boundary n X`: the set of boundary points of `X` as an `n`-dimensional manifold.
-/

namespace TopManifold

/-- The boundary `∂X` of a topological space `X`, seen as an `n`-dimensional manifold: the set of
the points `x` that admit a chart of type (ii), that is, a homeomorphism `Φ` from an open
neighbourhood of `x` onto an open subset of the closed half-space which sends `x` to the bounding
hyperplane.

By invariance of domain such a point has no neighbourhood homeomorphic to an open subset of `ℝⁿ`,
and for a manifold with boundary in Mathlib's sense this is the set `(𝓡∂ n).boundary X`.

See more: fnop-foundations-four-manifolds p.9
Convention: the half-space is Mathlib's, cut out by the coordinate of index 0, which plays the role of the source's last coordinate; the set is defined for every topological space, the source's manifolds being the spaces in which every point has a chart of type (i) or (ii). -/
def boundary (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source ∧ (Φ x).1 0 = 0}

end TopManifold
