/-
The skew-adjacency form of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The skew-adjacency form of a triangulation

The edges of a triangulation generate a lattice, the integer vectors indexed by the edges.  The
skew-adjacency matrix of the triangulation is the matrix of a bilinear form on this lattice.
The form governs the commutation of the monomials in the edges in the skein algebra of a marked
surface.

## Main definitions

* `Surface.IdealTriangulation.skewAdjacencyForm`: the bilinear form on the lattice of the edges
  of an ideal triangulation whose matrix is the skew-adjacency matrix.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- The *skew-adjacency form* `Q^Δ` of an ideal triangulation `T` with finitely many edges: the
integer bilinear form on the lattice `E → ℤ` of integer vectors indexed by the edges whose
matrix is the skew-adjacency matrix of `T`, `Surface.IdealTriangulation.skewAdjacency`.

Its value at two vectors `α`, `β` is the sum over all pairs of edges `i`, `j` of the products
`α i * Q i j * β j`, where `Q i j` is the entry of the matrix: the signed number of pairs of an
end of `i` and an end of `j` such that the end of `j` is the next one clockwise after the end of
`i` at a common vertex.  On the basis vectors of two edges the form gives the entry back, so it carries the same
information as the matrix.  The form is skew-symmetric.

See more: muller-skein-cluster-marked-surfaces p.23; muller-skein-cluster-marked-surfaces p.23
Convention: the lattice of the triangulation is taken as the integer vectors indexed by the edges, boundary edges included; an entry is `+1` for an end of the second edge immediately clockwise of an end of the first, as in `Surface.IdealTriangulation.skewAdjacency`. -/
noncomputable def skewAdjacencyForm (T : IdealTriangulation S F E) :
    LinearMap.BilinForm ℤ (E → ℤ) :=
  Matrix.toBilin' T.skewAdjacency

end Surface.IdealTriangulation
