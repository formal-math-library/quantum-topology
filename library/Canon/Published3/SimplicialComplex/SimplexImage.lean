/-
The simplices of isomorphic simplicial complexes.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.SimplicialComplex.SimplicialMap

/-!
# The bijection between the simplices of isomorphic complexes

A simplicial isomorphism is a bijection between the vertices of two simplicial complexes which, with
its inverse, carries simplices to simplices.  It carries the `q`-simplices of the first complex
bijectively to those of the second one.

## Main definition

* `Published3.simplexEquiv`: the bijection between the `q`-simplices.
-/

open Finset

namespace Published3

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W}

/-- The **bijection between the `q`-simplices** of the simplicial complexes `K` and `L` given by a
simplicial isomorphism `e`, a bijection of the vertices which is a simplicial map in both
directions.  A simplex goes to the set of the images of its vertices.

See more: standard textbooks
Convention: a simplex is given by its set of vertices, so that the orders of the vertices play no part. -/
def simplexEquiv (e : V ≃ W) (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) (q : ℕ) :
    K.Simplex q ≃ L.Simplex q where
  toFun s := ⟨s.vertices.image e, he _ s.mem, by
    rw [card_image_of_injective _ e.injective, s.card_eq]⟩
  invFun t := ⟨t.vertices.image e.symm, he' _ t.mem, by
    rw [card_image_of_injective _ e.symm.injective, t.card_eq]⟩
  left_inv s := AbstractSimplicialComplex.Simplex.ext (by simp [image_image])
  right_inv t := AbstractSimplicialComplex.Simplex.ext (by simp [image_image])

end Published3
