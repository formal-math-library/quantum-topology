/-
Linear simplices of a convex set and the group of linear chains.
-/
import Canon.Published3.SingularHomology.LinearSimplex

/-!
# Linear simplices

A linear simplex of a convex set `Y` is an affine map from the standard simplex to `Y`; it is given
by the images `w₀, …, wₙ` of the vertices.

## Main definitions

* `Published2.LinearChain Y n`: the linear `n`-chains of `Y`, the formal sums of linear simplices.
* `Published2.LinearChain.simplex hY w`: the linear simplex with the vertices `w`, as a map.
-/

universe u

noncomputable section

namespace Published2

variable {E : Type u}

/-- The group `LC_n(Y)` of **linear chains** of dimension `n` in the set `Y`: the free abelian group
on the linear simplices `[w₀, …, wₙ]`, the families of `n + 1` points of `Y`.

Original citation: Hatcher, Algebraic Topology, Proposition 2.21.
See more: Boardman, The Cone Operator in Singular Homology, 'Linear chains', (1)–(2)
Convention: a linear simplex, an affine map of the standard simplex to `Y`, is recorded by its list of vertices; `Y` is convex in the usual definition, and for other sets the same lists are taken. -/
abbrev LinearChain (Y : Set E) (n : ℕ) : Type u := (Fin (n + 1) → Y) →₀ ℤ

namespace LinearChain

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The **linear simplex** `[w₀, …, wₙ]` of a convex set `Y`: the map from the standard simplex to
`Y` that sends the point with barycentric coordinates `t` to `∑ᵢ tᵢ wᵢ`. It is the linear singular
simplex on the points `wᵢ`, whose convex hull lies in `Y`.

Original citation: Hatcher, Algebraic Topology, Proposition 2.21.
See more: Boardman, The Cone Operator in Singular Homology, 'Linear chains', (1)–(2); Frigerio and
Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307 -/
def simplex (hY : Convex ℝ Y) {n : ℕ} (w : Fin (n + 1) → Y) : C(stdSimplex ℝ (Fin (n + 1)), Y) :=
  Published3.linearSimplex (fun i => (w i : E))
    (convexHull_min (Set.range_subset_iff.2 fun i => (w i).2) hY)

end LinearChain

end Published2
