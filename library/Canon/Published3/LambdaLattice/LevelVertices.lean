import Canon.LambdaLattice.PrincipalGraph

/-!
# The levels of the Bratteli diagram of a λ-lattice

The Bratteli diagram of the tower `A 0 0 ⊆ A 0 1 ⊆ ⋯` of a λ-lattice has on its level `k` one vertex
for each simple summand of `A 0 k`. The new ones form the principal graph, the others are
reflections of vertices of the level `k - 2`. So every level is a set of vertices of the principal
graph.

## Main definition

* `Published3.TracialLattice.levelVertices L k`: the vertices of the principal graph on level `k`.
-/

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The vertices of the principal graph on level `k`** of the Bratteli diagram of a λ-lattice: the
new vertices of level `k`, which are those of depth `k`, and the vertices of which reflections lie
on level `k`, which are those of depth `k - 2`, `k - 4`, …. They correspond to the simple summands
of the algebra `A 0 k`.

See more: chen-standard-lambda-lattices p.58 -/
def levelVertices (L : LambdaLattice 𝔄) (k : ℕ) : Set L.PrincipalVertex :=
  {v | ∃ t, v.1 + 2 * t = k}

end Published3.TracialLattice
