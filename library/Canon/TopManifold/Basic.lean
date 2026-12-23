/-
Topological manifolds with boundary, after Friedl–Nagel–Orson–Powell, Chapter 2.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Topological manifolds

A topological manifold of dimension `n`, possibly with boundary, is a second countable Hausdorff
space in which every point has an `n`-dimensional chart.  A chart is any homeomorphism from an
open neighbourhood of the point onto an open subset of `ℝⁿ`, or onto an open subset of the closed
half-space that sends the point to the bounding hyperplane; it is not a member of a chosen atlas,
so being a manifold is a property of the topology alone.  Mathlib's half-space
`EuclideanHalfSpace n` is cut out by the coordinate of index `0`, so the bounding hyperplane is
`{y | y 0 = 0}`; it exists for `n ≠ 0` only, and a manifold of dimension `0` has charts of the
first kind alone.

## Main definitions

* `TopManifold.IsTopologicalManifold n X`: the space `X` is an `n`-dimensional manifold.  A
  surface is a manifold of dimension `2`.
-/

namespace TopManifold

/-- The topological space `X` is an `n`-dimensional manifold, possibly with boundary: it is second
countable and Hausdorff, and every point `x` of `X` has an `n`-dimensional chart, that is, a
homeomorphism `Φ` from an open neighbourhood of `x` onto either

* an open subset of `ℝⁿ` (a chart of type (i)), or
* for `n ≠ 0`, an open subset of the closed half-space, with `Φ x` on the bounding hyperplane (a
  chart of type (ii)).

A point with a chart of type (ii) is a boundary point, and the others are interior points.  A
surface is a manifold of dimension `2`; the manifolds of dimension `0` are the countable discrete
spaces.

See more: fnop-foundations-four-manifolds p.9
Convention: the half-space is Mathlib's, cut out by the coordinate of index 0, which plays the role of the source's last coordinate; in dimension 0, where there is no such coordinate, the charts are those of type (i). -/
def IsTopologicalManifold (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  SecondCountableTopology X ∧ T2Space X ∧
    ∀ x : X, (∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) ∨
      ∃ (_ : NeZero n) (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)),
        x ∈ Φ.source ∧ (Φ x).1 0 = 0

end TopManifold
