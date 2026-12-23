import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.LinearAlgebra.Determinant

/-!
# The local degree of a simplicial chain

A simplicial `n`-chain whose vertices are placed in an oriented `n`-dimensional vector space covers
a point in general position a certain number of times, counted with signs. This is Brouwer's degree
for piecewise-linear maps.

## Main definitions

* `Published.PiecewiseLinear.localDegree b x c p`: the local degree at `p` of the chain `c`, with
  the vertex `v` placed at `x v`.
-/

open AbstractSimplicialComplex

namespace Published.PiecewiseLinear

variable {V E : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **local degree** at the point `p` of an integral simplicial `n`-chain `c` whose vertices
`v` are placed at the points `x v` of an `n`-dimensional real vector space. It is the number of the
simplices `⟨v₀, …, vₙ⟩` of `c` whose images contain `p`, each counted with its coefficient, and with
the sign `1` or `-1` according to whether the vectors `x v₁ - x v₀, …, x vₙ - x v₀` are positively
or negatively oriented. The orientation is that of the basis `b`.

See more: standard textbooks
Convention: the point `p` is in general position, on the image of no simplex of dimension less than `n`; the formula leaves out the simplices that contain `p` on the boundary of their image. -/
noncomputable def localDegree (b : Module.Basis (Fin n) ℝ E) (x : V → E) (c : K.Simplex n →₀ ℤ)
    (p : E) : ℤ :=
  c.sum fun s m => (interior (convexHull ℝ (Set.range (x ∘ s.vertex)))).indicator
    (fun _ => m * SignType.sign (b.det fun i => x (s.vertex i.succ) - x (s.vertex 0))) p

end Published.PiecewiseLinear
