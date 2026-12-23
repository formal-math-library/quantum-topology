import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Algebra.Group.Action.Defs

/-!
# Equivariant triangulations

## Main definitions

* `Published3.IsEquivariantTriangulation G T`: the group `G` acts by simplicial maps for the
  triangulation `T` of a space.
-/

namespace Published3

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A triangulation `T` of a space on which a group `G` acts is **equivariant** when the action is
simplicial: every element of `G`, carried over to the polyhedron of the triangulation, takes each
simplex linearly into a simplex. As the same is asked of the inverse, the simplices are permuted.
If the space is a smooth manifold, the triangulation is a smooth equivariant
triangulation when it is also smooth (`SpaceTriangulation.IsSmooth`).

See more: standard textbooks
See more: schwede-global-homotopy-theory p.791
Convention: an element may take a simplex to itself without fixing its points; after one barycentric subdivision this no longer occurs. -/
def IsEquivariantTriangulation (G : Type*) [Group G] [MulAction G X]
    (T : SpaceTriangulation X E) : Prop :=
  ∀ g : G, T.complex.IsSimplexwiseLinear T.complex fun x => T.homeo.symm (g • T.homeo x)

end Published3
