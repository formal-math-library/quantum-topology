import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The associativity test

## Main definitions

* `Published2.PrincipalGraphPair.IsAssociativeBelow`: the associativity constraint as far as it can
  be read off the part of the graphs up to a given depth.
-/

namespace Published2.PrincipalGraphPair

open Published2.PointedGraph

variable {V W : Type} (P : PrincipalGraphPair V W)

/-- The **associativity test** at depth `n`: for a vertex `x` of depth less than `n` and a vertex
`y` of depth at most `n`, there are equally many paths either way around the 4-partite graph from
`x` to `y`. All these paths stay in the part of the graphs up to depth `n`, so the test can be made
when only this part is known.

See more: jones-morrison-snyder-index-5 p.31 -/
def IsAssociativeBelow (n : ℕ) : Prop :=
  ∀ x y, Sum.elim (depth P.principal) (depth P.dualPrincipal) x < n →
    Sum.elim (depth P.principal) (depth P.dualPrincipal) y ≤ n →
    Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
      Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y))

end Published2.PrincipalGraphPair
