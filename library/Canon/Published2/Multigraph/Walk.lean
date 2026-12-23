/-
Walks of given length in a multigraph.
-/
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fin.Basic

/-!
# Walks in a multigraph

## Main definitions

* `Published2.Multigraph.HasWalk G n x y`: a walk with `n` edges leads from `x` to `y`.
-/

namespace Published2.Multigraph

variable {α β : Type*}

/-- The multigraph `G` has a **walk of length** `n` from `x` to `y`: an alternating sequence
`x = v₀, e₁, v₁, …, eₙ, vₙ = y` of vertices and edges in which the edge `eᵢ` links `vᵢ₋₁` and `vᵢ`.
Vertices and edges may repeat.

See more: boden-karimi-classical-results-alternating p.14
Convention: the length is the number of edges, with repetitions; a walk of length zero is a single vertex. -/
def HasWalk (G : Graph α β) (n : ℕ) (x y : α) : Prop :=
  ∃ (v : Fin (n + 1) → α) (e : Fin n → β), v 0 = x ∧ v (Fin.last n) = y ∧ x ∈ G.vertexSet ∧
    ∀ i, G.IsLink (e i) (v i.castSucc) (v i.succ)

end Published2.Multigraph
