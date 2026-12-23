import Canon.Published3.SimplicialComplex.Deletion
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# The deletion of a vertex in a vector space

The deletion of a vertex from a complex of simplices in a real vector space.

## Main definitions

* `Published2.SimplicialDeletion.deletion K v`: the deletion of the vertex `v`.
-/

namespace Published2.SimplicialDeletion

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *deletion* of a vertex `v` from a simplicial complex `K` in a real vector space, also called
the *antistar* of `v`: the subcomplex of the simplices that do not have `v` as a vertex.  For a cone
with apex `v` it is the base of the cone.

See more: standard textbooks -/
def deletion (K : Geometry.SimplicialComplex ℝ E) (v : E) : Geometry.SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex :=
    Published3.SimplicialComplex.deletion K.toPreAbstractSimplicialComplex v
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

end Published2.SimplicialDeletion
