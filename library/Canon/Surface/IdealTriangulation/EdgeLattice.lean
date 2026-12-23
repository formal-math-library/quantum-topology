/-
The lattice of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Finsupp

/-!
# The lattice of a triangulation

The edges of a triangulation of a surface generate a lattice, the free abelian group on the
edges.  Its elements are the integer combinations of the edges; they index the monomials in the
edges, and the orientation matrix and the signed adjacency matrix of the triangulation are
integer matrices acting on it.

## Main definition

* `Surface.IdealTriangulation.EdgeLattice T`: the lattice `ℤΔ` of the triangulation `T`.
-/

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The lattice `ℤΔ` of an ideal triangulation `T` whose edges are indexed by `E`: the free
abelian group with basis the edges of `T`, as the group `E →₀ ℤ` of finitely supported functions
`α : E → ℤ` under addition of functions.  The function `α` is the integer combination of the
edges in which the edge `e` has the coefficient `α e`; the edge `e` itself is the function with
value `1` at `e` and `0` at the other edges.  The indexing of the edges by `E` identifies an
element with its family of coefficients, a tuple of integers with one entry for each edge.

The lattice is an abelian group, by the addition of `E →₀ ℤ`: integer combinations of the edges
are added coefficient by coefficient.

The lattice depends on `T` only through the indexing of its edges.  A triangulation of a marked
surface is an ideal triangulation of the complement of the marked points, and its arcs are the
edges; the lattice is defined for every ideal triangulation.

See more: muller-skein-cluster-marked-surfaces p.22 -/
def EdgeLattice (_T : IdealTriangulation S F E) : Type _ :=
  E →₀ ℤ
deriving AddCommGroup

end Surface.IdealTriangulation
