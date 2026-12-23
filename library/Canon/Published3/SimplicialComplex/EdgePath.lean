import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Edge paths

A path along the edges of a simplicial complex is given by the vertices through which it goes.

## Main definition

* `Published3.SimplicialComplex.IsEdgePath`: a list of vertices is an edge path from one vertex to
  another.
-/

namespace Published3.SimplicialComplex

variable {V : Type*}

/-- The list `p` is an **edge path** from `v` to `w` in the simplicial complex `K`, given by its
vertices: `v` is a vertex of `K`, the list begins with `v` and ends with `w`, and every two vertices
that follow each other in it are the ends of an edge, that is, belong to a simplex of `K`. The edge
path is closed if `v = w`.

See more: standard notion (Lupton and Scott, The simplicial loop space of a simplicial complex,
arXiv:2504.11223, §2; Lackenby, Topology and Groups, Definition III.22)
Convention: a path is given by its vertices in place of its edges, and may have no edge; the two ends of an edge may agree; a simplicial complex is Mathlib's `PreAbstractSimplicialComplex`: its simplices are finite subsets of `V`, and its vertices need not be all of `V`. -/
def IsEdgePath (K : PreAbstractSimplicialComplex V) (v w : V) (p : List V) : Prop :=
  {v} ∈ K.faces ∧ p.head? = some v ∧ p.getLast? = some w ∧
    p.IsChain fun x y => ∃ s : Finset V, s ∈ K.faces ∧ x ∈ s ∧ y ∈ s

end Published3.SimplicialComplex
