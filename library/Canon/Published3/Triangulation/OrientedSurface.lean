/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Logic.ExistsUnique

/-!
# Oriented triangulated surfaces

An oriented triangulated surface is determined by the orders in which its triangles are read
counterclockwise.

## Main definition

* `Published3.IsOrientedTriangulatedSurface T`: the triples `(a, b, c)` with `T a b c` are the
  positively ordered triangles of an oriented triangulated surface without boundary.
-/

namespace Published3

/-- The ternary relation `T` on the set `V` of vertices gives the positively ordered triangles of an
**oriented triangulated surface without boundary**: `T a b c` says that the surface has a triangle
with the vertices `a`, `b`, `c`, and that they are in counterclockwise order.  Every side of a
triangle belongs to exactly one other triangle, and the two triangles run through it in opposite
directions.

Original citation: Seifert, Threlfall, Lehrbuch der Topologie.
See more: standard notion (Friedl, Algebraic topology I - VI, Section 66.1: oriented closed pseudomanifolds;
Wilton, Riemann Surfaces, Definition 11.4; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592)
Convention: wider: the surface may be infinite or disconnected, and it is a pseudomanifold, in which the triangles round a vertex may form several discs. -/
structure IsOrientedTriangulatedSurface {V : Type*} (T : V → V → V → Prop) : Prop where
  /-- A triangle can be read from each of its vertices. -/
  rotate {a b c : V} : T a b c → T b c a
  /-- The other order of the vertices is negative; so the three vertices are different. -/
  not_swap {a b c : V} : T a b c → ¬ T b a c
  /-- Across every side lies exactly one triangle, which has the side in the other direction. -/
  existsUnique_across {a b c : V} : T a b c → ∃! d, T b a d

end Published3
