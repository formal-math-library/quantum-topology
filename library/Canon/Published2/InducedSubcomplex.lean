import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The full subcomplex spanned by a set of vertices

## Main definitions

* `Published2.inducedSubcomplex K A`: the full subcomplex of the simplicial complex `K` on the
  vertices that lie in `A`.
-/

namespace Published2

/-- The **full subcomplex** (or induced subcomplex) of a simplicial complex `K` that is spanned by a
set `A` of vertices: it consists of all simplices of `K` whose vertices lie in `A`. When the
vertices of `K` are labelled, the vertices with one label span such a subcomplex.

See more: standard textbooks
Convention: elements of `A` that are not vertices of `K` play no part. -/
def inducedSubcomplex {V : Type*} (K : PreAbstractSimplicialComplex V) (A : Set V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K ∧ (s : Set V) ⊆ A}
  isRelLowerSet_faces := fun _ hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hrs hr =>
    ⟨(K.isRelLowerSet_faces hs.1).2 hrs hr, (Finset.coe_subset.mpr hrs).trans hs.2⟩⟩

end Published2
