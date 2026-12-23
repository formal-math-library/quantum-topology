import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Triangulation.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of tetrahedra of a triangulation

The size of a triangulated 3-manifold is measured by the number of its tetrahedra.

## Main definitions

* `Published2.Triangulation.numTetrahedra T`: the number of tetrahedra of the triangulation `T`.
-/

namespace Published2.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- The **number of tetrahedra** `|T|` of a triangulation `T`: the number of its three-dimensional
simplices.

See more: lackenby-algorithms-3-manifold-theory p.3 ; hass-lagarias-pippenger-complexity p.11
Convention: triangulations are finite simplicial complexes with a homeomorphism onto the space; the space need not be a 3-manifold, and simplices of other dimensions are not counted. -/
noncomputable def numTetrahedra (T : TriangulationB X) : ℕ :=
  Nat.card (T.complex.Simplex 3)

end Published2.Triangulation
