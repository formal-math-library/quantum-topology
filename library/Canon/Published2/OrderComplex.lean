import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Preorder.Chain

/-!
# The order complex of a partially ordered set

The finite chains of a partially ordered set are the simplices of an abstract simplicial complex,
whose vertices are all the elements.
-/

namespace Published2.OrderComplex

/-- The **order complex** of a partially ordered set `P`: the abstract simplicial complex with the
elements of `P` as its vertices in which a nonempty finite set of elements is a simplex when it is
a chain, that is, when any two of its elements are comparable. So a `k`-simplex is a set
`{x₀, x₁, …, x_k}` with `x₀ < x₁ < ⋯ < x_k`.

See more: brady-mccammond-braids-posets-orthoschemes p.3 -/
def orderComplex (P : Type*) [PartialOrder P] : AbstractSimplicialComplex P where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set P)}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.mono (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem x := ⟨Finset.singleton_nonempty x, by simp⟩

end Published2.OrderComplex
