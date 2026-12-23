/-
Finite simplicial triangulations of topological spaces.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Defs

/-!
# Triangulations of topological spaces

A finite simplicial complex on the vertices `0, …, n - 1` is a family of nonempty sets of vertices,
the simplices, that contains every nonempty subset of each of its members and every single vertex.
It has a standard geometric realisation inside the standard simplex of `Fin n → ℝ`: the vertex `i`
sits at the `i`-th basis vector, and a simplex `s` spans the set of points of the standard simplex
that vanish outside `s`.  A triangulation of a topological space is such a complex together with a
homeomorphism from its realisation onto the space.

## Main definitions

* `AbstractSimplicialComplex.closedFace s`: the closed face of the standard simplex spanned by the
  vertices in `s`.
* `TriangulationB X`: a finite simplicial triangulation of the space `X`.
* `TriangulationB.complex T`: the simplicial complex of `T` as a term of Mathlib's
  `AbstractSimplicialComplex`.
* `AbstractSimplicialComplex.stdRealization K`: the geometric realisation of one of Mathlib's
  abstract simplicial complexes, and `TriangulationB.ofHomeomorph K e`: the triangulation given by
  such a complex and a homeomorphism from its realisation.
* `TriangulationB.simplex T s`: the closed simplex of `T` spanned by `s`, as a subset of `X`.

The tetrahedra of a triangulation `T` are the members of `T.faces` with four vertices; their number
is `{s | s ∈ T.faces ∧ s.card = 4}.ncard`.
-/

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- The closed face of the standard simplex of `ι → ℝ` spanned by the vertices in `s`: the points
with non-negative coordinates of sum one that vanish at every index outside `s`. -/
def closedFace (s : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∀ i, i ∉ s → x i = 0}

/-- The geometric realisation of one of Mathlib's abstract simplicial complexes `K` on a finite
vertex type `ι`, as a subset of `ι → ℝ`: the union, over the faces `s` of `K`, of the closed faces
of the standard simplex spanned by `s`. -/
abbrev stdRealization (K : AbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  ⋃ s ∈ K.faces, closedFace s

end AbstractSimplicialComplex

/-- A (finite, simplicial) triangulation of a topological space `X`: a finite simplicial complex
on the vertices `0, …, numVertices - 1`, given by the family `faces` of the vertex sets of its
simplices, together with a homeomorphism onto `X` from its geometric realisation, the union of the
closed faces of the standard simplex spanned by the simplices.  The dimension is not restricted;
for a triangulation of a `3`-manifold the tetrahedra are the simplices with four vertices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
Convention: the complex is finite, so the space is compact, and is given by the nonempty vertex sets of its simplices (the empty set is not one); its realisation is the standard one, the union in ℝ^numVertices of the convex hulls of the basis vectors of the simplices; the space need not be a manifold. -/
structure TriangulationB (X : Type*) [TopologicalSpace X] where
  /-- The number of vertices of the triangulation. -/
  numVertices : ℕ
  /-- The simplices of the triangulation, each given by the set of its vertices. -/
  faces : Set (Finset (Fin numVertices))
  /-- A simplex has at least one vertex. -/
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  /-- A nonempty set of vertices of a simplex is a simplex (a face of it). -/
  down_closed : ∀ s ∈ faces, ∀ t : Finset (Fin numVertices), t ⊆ s → t.Nonempty → t ∈ faces
  /-- Every vertex is a simplex. -/
  singleton_mem : ∀ v : Fin numVertices, {v} ∈ faces
  /-- The homeomorphism from the geometric realisation of the complex onto the space. -/
  toHomeomorph : ↥(⋃ s ∈ faces, AbstractSimplicialComplex.closedFace s) ≃ₜ X

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The simplicial complex of a triangulation as a term of Mathlib's `AbstractSimplicialComplex`:
its faces are the simplices of the triangulation.  The homeomorphism of the triangulation is
defined on its realisation.

See more: standard textbooks
Convention: the value is a term of Mathlib's structure `AbstractSimplicialComplex`, a family of nonempty finite sets of vertices that contains every nonempty subset of its members and every single vertex; its faces are exactly the simplices of the triangulation. -/
abbrev complex (T : TriangulationB X) : AbstractSimplicialComplex (Fin T.numVertices) where
  faces := T.faces
  isRelLowerSet_faces := fun s hs =>
    ⟨T.nonempty_of_mem s hs, fun t hts ht => T.down_closed s hs t hts ht⟩
  singleton_mem := T.singleton_mem

/-- The triangulation of `X` given by one of Mathlib's abstract simplicial complexes on the
vertices `0, …, n - 1` and a homeomorphism from its realisation onto `X`. -/
abbrev ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (e : K.stdRealization ≃ₜ X) :
    TriangulationB X where
  numVertices := n
  faces := K.faces
  nonempty_of_mem _ hs := (K.isRelLowerSet_faces hs).1
  down_closed _ hs _ hts ht := (K.isRelLowerSet_faces hs).2 hts ht
  singleton_mem := K.singleton_mem
  toHomeomorph := e

/-- The closed simplex with vertex set `s` in the space `X` triangulated by `T`: a vertex, edge,
triangle, tetrahedron, … of the triangulation, regarded as a closed subset of `X`.  This is how a
triangulation of a manifold is spoken of when a surface is said to meet a tetrahedron.  As `T`
consists of a complex and a homeomorphism from its realisation onto `X`, this subset is the image
under that homeomorphism of the geometric simplex on the basis vectors indexed by `s`.

See more: hass-lagarias-pippenger-complexity p.11
Convention: simplices are closed and are subsets of the triangulated space, obtained from the standard realisation by the homeomorphism of the triangulation; outside the domain, for a vertex set that is not a simplex of the complex, the value is the union of the simplices with vertices in it (empty for no vertices). -/
def simplex (T : TriangulationB X) (s : Finset (Fin T.numVertices)) : Set X :=
  T.toHomeomorph '' (Subtype.val ⁻¹' AbstractSimplicialComplex.closedFace s)

end TriangulationB
