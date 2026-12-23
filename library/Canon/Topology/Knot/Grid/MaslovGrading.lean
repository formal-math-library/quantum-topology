import Canon.Topology.Knot.Grid.Grading

/-!
# The Maslov grading of a grid state

For a toroidal grid diagram `G` of grid number `n`, cut open to the fundamental domain
`[0, n) × [0, n)`, a grid state is a set of `n` lattice points and the `O`-markings are `n`
points with half-integer coordinates.  `Grid.maslovGrading` is the function
`M(x) = J(x, x) - 2 J(x, O) + J(O, O) + 1` built from the pair counts `Grid.countI` and their
symmetrisation `Grid.countJ`.
-/

namespace Grid

variable {n : ℕ}

/-- The Maslov grading `M(x) = J(x, x) - 2 J(x, O) + J(O, O) + 1` of the grid state `x` of the
grid diagram `G`, a rational number.  Here `I(A, B)` is the number of pairs `(a, b)`, `a ∈ A`,
`b ∈ B`, with `a` strictly below and strictly to the left of `b`, and
`J(A, B) = (I(A, B) + I(B, A)) / 2`; the state is the point set `statePoints x` and the
`O`-markings are the points `oPoints G`, the centres of the marked squares.

See more: standard textbooks
Convention: a grid state is recorded by the permutation x taking the vertical circle i to the horizontal circle x(i), so its points in the square 0 ≤ s, t < n are the (i, x(i)); the O of column i lies in row G.O i and is the point (i + 1/2, G.O i + 1/2). -/
def maslovGrading (G : GridDiagram n) (x : Equiv.Perm (Fin n)) : ℚ :=
  countJ (statePoints x) (statePoints x) - 2 * countJ (statePoints x) (oPoints G) +
    countJ (oPoints G) (oPoints G) + 1

end Grid
