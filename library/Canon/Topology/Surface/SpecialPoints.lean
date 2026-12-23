/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Special points on the boundary of a surface with marked points

Fock and Goncharov take an oriented surface `S` with holes and finitely many marked points on
its boundary.  The holes without marked points are shrunk to punctures, and the boundary of
what remains, without the marked points, falls into connected components: the open arcs between
neighbouring marked points.  A choice of special points takes one point on each of these arcs.

The holes of the surface are seen here through the components of its boundary: a component of
the boundary that contains no marked point belongs to a hole that is shrunk to a puncture, and
it carries no special point.

## Main definitions

* `ModelWithCorners.markedBoundary I M`: the boundary of the surface after the holes without
  marked points are shrunk to punctures, without the punctures and the marked points.
* `ModelWithCorners.IsSpecialPoints I M P`: `P` is a choice of special points, one in each
  connected component of `I.markedBoundary M`.
-/

open Set

namespace ModelWithCorners

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S]

/-- The part of the boundary of `S` that carries the special points, for the set `M` of marked
points: the points of the boundary that are not marked and whose component of the boundary
contains a marked point.  The other components of the boundary belong to the holes without
marked points, which are shrunk to punctures and left out. -/
def markedBoundary (M : Set S) : Set S :=
  {x | x ∈ I.boundary S ∧ x ∉ M ∧ (connectedComponentIn (I.boundary S) x ∩ M).Nonempty}

/-- `P` is a choice of special points on the surface `S` with the set `M` of marked points on
its boundary.  Every hole of `S` whose boundary contains no marked point is shrunk to a
puncture; the boundary of the rest, without the punctures and the marked points, is
`I.markedBoundary M`.  A special point is a point of this set, and a choice of special points is
a set `P` of such points that has exactly one point in every connected component of
`I.markedBoundary M`.

See more: fock-goncharov-quantum-dilogarithm p.47
See more: fock-goncharov-quantum-dilogarithm p.46
Convention: `S` may be any manifold with boundary and `M` any set; the source has an oriented surface with holes and finitely many marked points on its boundary, and the orientation plays no role. A hole is taken through its boundary, a connected component of the boundary of `S`. -/
def IsSpecialPoints (M P : Set S) : Prop :=
  P ⊆ I.markedBoundary M ∧
    ∀ x ∈ I.markedBoundary M, ∃! y, y ∈ P ∧ y ∈ connectedComponentIn (I.markedBoundary M) x

end ModelWithCorners
