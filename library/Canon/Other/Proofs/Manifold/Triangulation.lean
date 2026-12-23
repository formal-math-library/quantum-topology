import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Defs

/-!
# Finite triangulations of topological spaces

The geometric realisation of a finite abstract simplicial complex, sitting in the standard simplex
of its vertices, and triangulations of a space by such complexes.
-/

open Set

namespace Canon

variable {V : Type*} [Fintype V]

/-- The closed simplex spanned by a set `s` of vertices inside the standard simplex on `V`: the
points whose barycentric coordinates are non-negative, add up to one and vanish outside `s`. -/
def closedSimplex (s : Finset V) : Set (V → ℝ) :=
  {x ∈ stdSimplex ℝ V | ∀ v ∉ s, x v = 0}

/-- The standard geometric realisation of a finite simplicial complex with vertex set `V`: the
union in `V → ℝ` of the simplices that its faces span on the coordinate unit vectors.

-/
def geometricRealization (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  ⋃ s ∈ K.faces, closedSimplex s

/-- A finite triangulation of a topological space `M`: a simplicial complex with finitely many
simplices, together with a homeomorphism from its geometric realisation onto `M`. The space is
arbitrary; a triangulated manifold is the case in which `M` is a manifold.



-/
structure Triangulation (M : Type*) [TopologicalSpace M] where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The simplicial complex. -/
  complex : AbstractSimplicialComplex (Fin numVertices)
  /-- The homeomorphism from the geometric realisation onto the space. -/
  homeo : geometricRealization complex ≃ₜ M

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The closed subset of the space that corresponds to the simplex with vertex set `s`. It is
empty for `s = ∅`; for a face it is homeomorphic to a simplex of dimension `s.card - 1`. -/
def simplex (s : Finset (Fin T.numVertices)) : Set M :=
  T.homeo '' (Subtype.val ⁻¹' closedSimplex s)

open Classical in
/-- The simplices of dimension `k` of a triangulation: the faces with `k + 1` vertices.

-/
noncomputable def simplicesOfDim (k : ℕ) : Finset (Finset (Fin T.numVertices)) :=
  {s | s ∈ T.complex.faces ∧ s.card = k + 1}

/-- The number of tetrahedra of a triangulation, the measure of size of a triangulated
3-manifold.

-/
noncomputable def numTetrahedra : ℕ :=
  (T.simplicesOfDim 3).card

end Triangulation

end Canon
