/-
The homotopy colimit of a constant diagram of simplicial sets.
-/
import Canon.HigherCat.HomotopyColimit

/-!
# The homotopy colimit of a constant diagram

The homotopy colimit of a diagram of simplicial sets on a small category `J` has for `k`-simplices
the chains `j₀ ⟶ ⋯ ⟶ jₖ` of `J` with a `k`-simplex of the value at `j₀`.  If all values are one
simplicial set `K` and the maps of the diagram are identities, the simplex of `K` does not depend on
the chain, and the homotopy colimit is the product of `K` with the nerve of `J`.

## Main definition

* `Published3.constantHocolimComparison J K`: the comparison of the homotopy colimit of the constant
  diagram with the product.
-/

namespace Published3

universe u

open CategoryTheory MonoidalCategory Simplicial

/-- The **homotopy colimit of the constant diagram** with the value `K` on the small category `J`,
as the product of `K` with the nerve of `J`: the map of simplicial sets that sends a chain
`j₀ ⟶ ⋯ ⟶ jₖ` of `J` with a `k`-simplex `x` of `K` to the pair of `x` and the chain.  Its first
component is the projection of the homotopy colimit to the value of the diagram.

Original citation: Bousfield, Kan, Homotopy limits, completions and localizations.
See more: standard notion (Nikolaus, Scholze, On topological cyclic homology, arXiv:1707.01799, Appendix C;
Chachólski, Scherer, Representations of spaces, arXiv:math/0511577, Section 7). -/
def constantHocolimComparison (J : Type u) [SmallCategory J] (K : SSet.{u}) :
    (HigherCat.homotopyColimit J).obj ((Functor.const J).obj K) ⟶ K ⊗ nerve J where
  app k := ↾fun c => ((c.obj 0).2, c ⋙ CategoryOfElements.π _)
  naturality k l θ := by
    ext c
    refine Prod.ext ?_ rfl
    exact congrArg (K.map θ) (c.map (homOfLE (Fin.zero_le
      ((SimplexCategory.toCat.map θ.unop).toFunctor.obj (0 : Fin (l.unop.len + 1)))))).2.symm

end Published3
