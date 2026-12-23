/-
The framed manifold of a framed bordism.
-/
import Canon.Lemmas.Bordism.Higher.FramingGraph

/-!
# The manifold of a framed bordism

A framed bordism is a manifold with a framing and with intervals that say where it is cut.  Without
the intervals it is a framed manifold, on which factorization homology for instance has a value.

## Main definition

* `Published3.framedBordismManifold x`: the framed manifold of the framed bordism `x`.
-/

open CategoryTheory Opposite Simplicial HigherBord
open FactorizationHomology (FramedManifold)

namespace Published3

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The **manifold of a framed bordism** `(M, triv, I)`: the `n`-dimensional submanifold `M` of some
`ℝ^r × ℝ^n` with its framing `triv`, a trivialisation of its tangent bundle.  The intervals `I` are
forgotten, and what `M` has over them is kept.  A bordism of dimension below `n` appears here
thickened: the manifold of the framed point is an open cube.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: a framed bordism is a vertex of a level of the value at ⟨1⟩ of the Γ-object of framed bordisms, a framing being a structure for the trivial bundle over a point. -/
def framedBordismManifold (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    FramedManifold n where
  graph := {g | ∃ z ∈ x.1.2 0, g = ((z.1.1.1, z.1.1.2.1), z.1.2,
    WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from z.2.2))}
  isFramingGraph := by
    obtain ⟨τ, -, hτ⟩ := x.2.1.choose_spec 0
    exact hτ ▸ τ.isFramingGraph_graphInf

end Published3
