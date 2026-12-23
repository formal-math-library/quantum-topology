import Canon.Published2.FatGraph.Face

/-!
# The corners of the faces of a fat graph

Gluing a disc into every boundary walk of a fat graph gives a closed surface with a cell
decomposition: the discs are the faces, and the corners of a face are the vertices that its boundary
walk passes.

## Main definitions

* `Published2.FatGraph.IsCorner Γ x p`: the vertex `x` is a corner of the face `p`.
-/

namespace Published2.FatGraph

variable {V L : Type*}

/-- The vertex `x` of a fat graph is a corner of the face `p`: the boundary walk of `p` arrives at
`x` along some link. A vertex without links is the only corner of its face, the complement of a
point in a sphere.

See more: standard textbooks
Convention: a vertex without links has one face, as in the fat graphs of the library, and is a corner of it. -/
def IsCorner (Γ : FatGraph V L) (x : V) (p : Face Γ) : Prop :=
  (∃ i, Γ.target i = x ∧ faceOf Γ i = p) ∨ ∃ h, Sum.inr ⟨x, h⟩ = p

end Published2.FatGraph
