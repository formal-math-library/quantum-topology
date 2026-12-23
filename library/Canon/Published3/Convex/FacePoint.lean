/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Convex.Flag
import Mathlib.Analysis.Convex.Intrinsic

/-!
# The points inside the faces of one dimension

A face of a convex set `P` is cut out of `P` by the largest value of a linear functional on `P`.
The relative interiors of the faces of a polyhedron divide it into vertices, open edges, and so
on, up to its own relative interior.

## Main definitions

* `Published3.facePoints P k`: the points of `P` in the relative interior of a face of
  dimension `k`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The points of the convex set `P` in the **relative interior of a face of dimension `k`**, that
is, in the interior of the face within its affine span.  The set `P` is one of its own faces.

For a polyhedron of dimension `n` the points for `k = 0` are the vertices, those for `k = 1` lie
inside the edges and those for `k = n - 1` inside the facets.

See more: Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi Diagrams
and Delaunay Triangulations, arXiv:0805.0292, Definition 4.2, Proposition 4.6
Convention: `P` may be any set in a real topological vector space; the usual definition takes polytopes. -/
def facePoints (P : Set E) (k : ℕ) : Set E :=
  {x | ∃ F, IsFace P k F ∧ x ∈ intrinsicInterior ℝ F}

end Published3
