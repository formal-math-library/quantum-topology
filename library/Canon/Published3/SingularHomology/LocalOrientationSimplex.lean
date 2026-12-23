/-
Singular simplices that represent a local orientation of a space at a point.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.AlgebraicTopology.SingularChain
import Canon.TopManifold.LocalOrientation

/-!
# Singular simplices that represent a local orientation

A local orientation of a manifold `M` of dimension `n` at a point `x` is a generator of the local
homology group `H_n(M, M ∖ {x}; ℤ)`.  A single singular `n`-simplex can represent it: for instance
an embedded simplex with `x` in its interior.

## Main definition

* `Published3.RepresentsLocalOrientation s x`: the class of the singular simplex `s` is a local
  orientation at `x`.
-/

namespace Published3

open AlgebraicTopology CategoryTheory Simplicial Opposite

/-- The singular `n`-simplex `s` of the space `X` **represents a local orientation** at the point
`x`: its boundary is a chain of `X ∖ {x}`, so that it is a cycle relative to `X ∖ {x}`, and its
class in `H_n(X, X ∖ {x}; ℤ)` is a local orientation, a generator of this group.

See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 1.2; Friedl, Algebraic topology I-VI,
§86.4; Miller, Lectures on Algebraic Topology
Convention: `X` may be any space; a standard treatment has a manifold of dimension `n`. -/
def RepresentsLocalOrientation {n : ℕ} {X : Type*} [TopologicalSpace X]
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (x : X) : Prop :=
  singularChainBoundary X n
      (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm s) 1) ∈
    singularChainsIn X {x}ᶜ (n - 1) ∧
  ∃ μ : TopManifold.LocalOrientation ℤ n X x,
    μ.val = relativeHomology.ofSimplex ℤ Set.univ {x}ᶜ (Set.subset_univ _) n s

end Published3
