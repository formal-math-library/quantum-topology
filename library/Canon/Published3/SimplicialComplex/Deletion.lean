import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The deletion of a vertex from a simplicial complex

A simplicial complex is the union of the closed star of a vertex and of the deletion of the vertex,
and these two subcomplexes meet in the link.

## Main definitions

* `Published3.SimplicialComplex.deletion K v`: the deletion of the vertex `v` from `K`.
-/

namespace Published3.SimplicialComplex

/-- The **deletion** of a vertex `v` from a simplicial complex `K`: the subcomplex of the simplices
of `K` that do not have `v` as a vertex.

See more: standard textbooks -/
def deletion {V : Type*} (K : PreAbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {s ∈ K.faces | v ∉ s}
  isRelLowerSet_faces := fun _ hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
    ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, fun h => hs.2 (hts h)⟩⟩

end Published3.SimplicialComplex
