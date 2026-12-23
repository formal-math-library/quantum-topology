/-
Marked surfaces with boundary edges: compact oriented surfaces with finitely many disjoint
parametrised arcs in the boundary.
-/
import Canon.Skein.Stated
import Mathlib.Topology.UnitInterval

/-!
# Marked surfaces with boundary edges

A marked surface, in the sense of Karuo and Korinman, is a compact oriented surface together
with a finite set of pairwise disjoint arcs embedded in its boundary, the boundary edges, each
with a parametrisation by the closed unit interval that follows the direction of the boundary.
Surfaces are compact Hausdorff smooth manifolds modelled on the closed half-plane, so that they
may have a boundary.

## Main definitions

* `Skein.BoundaryEdgeSurface S A`: the structure of a marked surface on the compact surface `S`
  with the set `A` of boundary edges.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **marked surface with boundary edges** `(S, A)`: a compact oriented surface `S` together
with a finite set `A` of pairwise disjoint arcs embedded in the boundary of `S`, the boundary
edges, each equipped with a parametrisation by the closed unit interval that is an oriented
embedding onto the edge.  The surface `S` is a compact Hausdorff smooth manifold modelled on the
closed half-plane `{x₀ ≥ 0}`.  The orientation of `S` orients its boundary, and a map `φ` from
the unit interval is an oriented embedding into the boundary when `φ t = ψ (0, -t)` for an
orientation-preserving chart `ψ` of `S` at the boundary, defined on the half-plane, whose
boundary line is oriented in the direction of decreasing `x₁`.  The surface need not be
connected; its boundary may be empty, and so may `A`.

See more: karuo-korinman-semi-weight p.6
Convention: the boundary is oriented with the outward normal first, so the boundary circle of a disc in the plane runs counterclockwise; an oriented embedding of the interval into the boundary is a restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` at the boundary. -/
structure BoundaryEdgeSurface (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (A : Set (Set S)) where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) S
  /-- There are finitely many boundary edges. -/
  finite : A.Finite
  /-- The parametrisation of each boundary edge by the closed unit interval. -/
  param : A → unitInterval → S
  /-- The parametrisation of a boundary edge is onto that edge. -/
  range_param : ∀ a : A, Set.range (param a) = a
  /-- The parametrisation of a boundary edge is an oriented embedding into the boundary: the
  restriction of an orientation-preserving chart at the boundary to a segment of the boundary
  line of the half-plane, run through in the direction of the boundary. -/
  isOrientedEmbedding_param : ∀ a : A, ∃ ψ : EuclideanHalfSpace 2 → S,
    IsOrientedHalfDisc orientation ψ ∧
      ∀ t : unitInterval, param a t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩
  /-- Two different boundary edges are disjoint. -/
  pairwiseDisjoint : A.PairwiseDisjoint id

end Skein
