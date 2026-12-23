import Canon.Triangulation.Basic

/-!
# Simplicial complexes with truncated vertices

* `Published2.TruncatedComplex.polyhedron`: the union of given simplices, cut off at the ideal
  vertices.
-/

namespace Published2.TruncatedComplex

/-- The space of a partially ideal triangulation whose simplices are given by their vertex sets, the
members of `S`.  The simplices are those of the standard simplex of `ι → ℝ`, which has the basis
vectors as its vertices, and the corners at the ideal vertices, the members of `I`, are truncated:
of the union of the simplices remain the points with barycentric coordinate at most `2 / 3` at every
ideal vertex.

See more: detcherry-kalfagianni-gromov-norm p.7
Convention: the depth of the truncation is chosen so that the parts cut off at different ideal vertices are disjoint; it is enough that `S` contains the largest simplices, and simplices of any dimension are allowed, as for a polyhedron. -/
def polyhedron {ι : Type*} [Fintype ι] (S : Set (Finset ι)) (I : Set ι) : Set (ι → ℝ) :=
  {x ∈ ⋃ s ∈ S, AbstractSimplicialComplex.closedFace s | ∀ v ∈ I, x v ≤ 2 / 3}

end Published2.TruncatedComplex
