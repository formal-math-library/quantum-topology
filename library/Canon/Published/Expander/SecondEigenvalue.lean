/-
The second eigenvalue of a regular graph, and Cayley graphs of finite groups.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# The second eigenvalue of a regular graph

The expansion of a finite regular graph is measured by the eigenvalues of its adjacency matrix.  The
constant functions are eigenfunctions for the degree, which is the largest eigenvalue; the smaller
the other eigenvalues are in absolute value, the better the graph expands.  The quantum Tanner codes
are built from Cayley graphs of finite groups that expand well in this sense.

## Main definitions

* `Published.Expander.secondEigenvalue`: the largest absolute value `λ(𝒢)` of the other eigenvalues.
* `Published.Expander.cayleyMatrix`: the adjacency matrix of the Cayley graph of a family of
  elements of a finite group.
-/

namespace Published.Expander

/-- The second eigenvalue `λ(𝒢) = max {|λ₂|, |λₙ|}` in absolute value of a finite regular graph `𝒢`
with adjacency matrix `A`, whose eigenvalues are `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`.  It is given here as the
norm of `A` on the functions with sum zero, for the Euclidean norm: the least `c ≥ 0` such that
`‖A f‖ ≤ c ‖f‖` for every function `f` on the vertices whose values add up to zero.

See more: abn-nlts-hamiltonians-good p.9
Convention: the graph may have loops and multiple edges, the entry of `A` at two vertices being the number of edges from one to the other, and need not be symmetric; for a symmetric regular graph the norm is the maximum of the source. -/
noncomputable def secondEigenvalue {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘L (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ.subtypeL‖

/-- The adjacency matrix of the Cayley graph of a family `s` of elements of a finite group `G`.  The
vertices are the elements of `G`, and every index `i` gives an edge from each `g` to `s i * g`; so
the entry at `(g, h)` is the number of indices `i` with `s i * g = h`.

See more: abn-nlts-hamiltonians-good p.7
Convention: the generators are a family and may repeat, and the family need not be closed under inverses nor generate the group; the source's case is a symmetric generating set. -/
def cayleyMatrix {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι] (s : ι → G) : Matrix G G ℝ :=
  Matrix.of fun g h => ((Finset.univ.filter fun i => s i * g = h).card : ℝ)

end Published.Expander
