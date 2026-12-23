/-
Transversal intersection of two submanifolds of a vector space at a point.
-/
import Canon.Bordism.Higher.TangentSpace

/-!
# Transversal intersection at a point

Two submanifolds of a real vector space intersect transversally at a common point when their
tangent spaces there together span the whole space.

## Main definitions

* `Published2.Submanifold.IntersectTransversallyAt S T x`: the sets `S` and `T` are submanifolds
  near their common point `x` and intersect transversally there.
-/

open scoped Topology

namespace Published2.Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subsets `S` and `T` of the finite-dimensional real normed space `E` **intersect
transversally at the point** `x`: the point lies on both, the parts of `S` and of `T` in some
neighbourhood of `x` are smooth submanifolds of `E`, of any dimensions, and the tangent spaces of
`S` and of `T` at `x` together span `E`.  For two curves in the plane this says that their tangent
lines at `x` are different.

See more: standard textbooks -/
def IntersectTransversallyAt (S T : Set E) (x : E) : Prop :=
  x ∈ S ∩ T ∧
    (∃ U ∈ 𝓝 x, ∃ k l, HigherBord.IsSubmanifold k (S ∩ U) ∧ HigherBord.IsSubmanifold l (T ∩ U)) ∧
    HigherBord.tangentSpace S x ⊔ HigherBord.tangentSpace T x = ⊤

end Published2.Submanifold
