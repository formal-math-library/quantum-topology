import Canon.Topology.CoveringSpace
import Canon.Topology.UniversalCover

/-!
# The universal covering space of a pointed space

The universal covering space of a pointed space `(X, x)` as one object: a covering space of `X`
whose total space is simply connected, together with a base point of the total space over `x`.
The property `IsUniversalCovering` says this of a map and a point that are given; the structure
here bundles the total space, the covering projection and the base point.

## Main definitions

* `UniversalCoveringSpace X x`: the universal covering spaces of the pointed space `(X, x)`.
-/

universe u v

/-- A universal covering space of the pointed space `(X, x)`: a covering space of `X`, that is a
space `Total` with a covering map `proj` to `X`, and a base point `basePoint` of `Total`, such
that `Total` is simply connected and `proj` maps `basePoint` to `x`. When `X` is locally
path-connected, such a pointed covering space maps to every pointed covering space of `(X, x)`
by exactly one map of covering spaces that respects the base points, and so any two of them
are isomorphic by a unique isomorphism of pointed covering spaces; when `X` is moreover
path-connected and semi-locally simply connected, one exists.

See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 7.4; May, A
Concise Course in Algebraic Topology; Powell, Algebraic Topology IV
Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 7.4; May, A
Concise Course in Algebraic Topology; Powell, Algebraic Topology IV
Convention: the base may be any topological space; connectedness assumptions are made where the universal property and the existence are proved, not in the definition. -/
structure UniversalCoveringSpace (X : Type u) [TopologicalSpace X] (x : X) extends
    CoveringSpace.{u, v} X where
  /-- The base point of the total space. -/
  basePoint : Total
  /-- The projection is a covering map with simply connected total space, and it maps the base
  point to the base point of `X`. -/
  isUniversalCovering : IsUniversalCovering proj basePoint x
