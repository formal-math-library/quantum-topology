import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# The biunitary connection of the `SU(3)` subfactors

The graph `𝒜^(k+3)` has as vertices the dominant weights `(a, b)` of `sl(3)` of level at most `k`,
that is, the pairs of natural numbers with `a + b ≤ k`. It has an edge from a vertex to each vertex
that arises from it by adding a weight of the vector representation, `(1, 0)`, `(-1, 1)` or
`(0, -1)`. Ocneanu cells are numbers on the triangles of this graph. They give the Boltzmann
weights of two paths of length two with the same ends, and these give a biunitary connection.

For `k = 4` it is known to be the connection of the `su(3)_4` subfactor, whose index is about
`5.04892`. The four-partite graph of this subfactor is the component of the square of graphs with
the corners `(0, 1)`, `(0, 0)`, `(0, 0)` and `(1, 0)`. For `k = 0` the graph is a vertex without
edges.

## Main definitions

* `Published5.SuThree.cell`: the Ocneanu cells of the graph `𝒜^(k+3)`.
* `Published5.SuThree.connection`: the connection that they give.
-/

open Complex SmallIndexSubfactors

namespace Published5.SuThree

/-- The quantum integer `[m] = (q^m - q^(-m)) / (q - q^(-1))` at `q = e^{πi/(k+3)}`, as a quotient
of two sines. -/
noncomputable def quantum (k m : ℕ) : ℝ :=
  Real.sin (m * (Real.pi / (k + 3))) / Real.sin (Real.pi / (k + 3))

/-- The vertices of the graph `𝒜^(k+3)`. -/
def vertices (k : ℕ) : Finset (ℕ × ℕ) :=
  {v ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1) | v.1 + v.2 ≤ k}

/-- There is an edge from `v` to `w`: the difference `w - v` is `(1, 0)`, `(-1, 1)` or `(0, -1)`. -/
abbrev IsEdge (v w : ℕ × ℕ) : Prop :=
  w = (v.1 + 1, v.2) ∨ (w.1 + 1, w.2) = (v.1, v.2 + 1) ∨ (w.1, w.2 + 1) = v

/-- The entry of the Frobenius-Perron eigenvector at the vertex `(a, b)`: the quantum dimension
`[a + 1] [b + 1] [a + b + 2] / [2]`. -/
noncomputable def weight (k : ℕ) (v : ℕ × ℕ) : ℝ :=
  quantum k (v.1 + 1) * quantum k (v.2 + 1) * quantum k (v.1 + v.2 + 2) / quantum k 2

/-- The Ocneanu cells of the graph `𝒜^(k+3)`. The triangle with the vertices `(a, b)`, `(a + 1, b)`
and `(a, b + 1)` has the cell `√([a+1] [a+2] [b+1] [b+2] [a+b+2] [a+b+3]) / [2]`, and the triangle
with the vertices `(a + 1, b)`, `(a, b + 1)` and `(a + 1, b + 1)` has the cell
`√([a+1] [a+2] [b+1] [b+2] [a+b+3] [a+b+4]) / [2]`. In both cases `a` and `b` are the least
coordinates of the three vertices, and the last two factors are `[c+1] [c+2]` for the greatest sum
`c` of the coordinates of a vertex.

See more: D. E. Evans and M. Pugh, Ocneanu cells and Boltzmann weights for the SU(3) ADE graphs (2009), the graphs 𝒜^(n)
Convention: the level is `k = n - 3`; a cell is named by the three vertices of its triangle, as the graph has no multiple edges, and three pairs that form no triangle `u → v → w → u` of the graph get the value `0`. -/
noncomputable def cell (k : ℕ) (u v w : ℕ × ℕ) : ℝ :=
  if (u ∈ vertices k ∧ v ∈ vertices k ∧ w ∈ vertices k) ∧
      IsEdge u v ∧ IsEdge v w ∧ IsEdge w u then
    let a := min u.1 (min v.1 w.1)
    let b := min u.2 (min v.2 w.2)
    let c := max (u.1 + u.2) (max (v.1 + v.2) (w.1 + w.2))
    √(quantum k (a + 1) * quantum k (a + 2) * quantum k (b + 1) * quantum k (b + 2) *
      quantum k (c + 1) * quantum k (c + 2)) / quantum k 2
  else 0

/-- The Boltzmann weight of the paths `u → v → w` and `u → v' → w`: the product of the cells of
the two triangles that the edge `w → u` closes, divided by the weights of `u` and `w`. -/
noncomputable def boltzmann (k : ℕ) (u v v' w : ℕ × ℕ) : ℝ :=
  cell k u v w * cell k u v' w / (weight k u * weight k w)

/-- The square of graphs that carries the connection: each of its four sides is the graph
`𝒜^(k+3)`, directed from the first to the last corner. -/
noncomputable def square (k : ℕ) :
    Square (vertices k) (vertices k) (vertices k) (vertices k) where
  top u v := IsEdge u.1 v.1
  left u v := IsEdge u.1 v.1
  right v w := IsEdge v.1 w.1
  bottom v w := IsEdge v.1 w.1
  wX u := weight k u
  wY v := weight k v
  wZ v := weight k v
  wU w := weight k w

/-- The `SU(3)` connection on the graph `𝒜^(k+3)`. With `q = e^{πi/(k+3)}`, the square of the two
paths `u → v → w` and `u → v' → w` has the value `q^{2/3} δ - q^{-1/3} U`, where `δ` is `1` if
`v = v'` and `0` otherwise, and `U` is the Boltzmann weight of the two paths.

See more: D. E. Evans and M. Pugh, Ocneanu cells and Boltzmann weights for the SU(3) ADE graphs (2009), the connection of a system of cells
See more: amp-classification-subfactors-index p.11
See more: amp-classification-subfactors-index p.13
Convention: the arguments are `u`, `w`, `v'`, `v` in this order. The whole graph stands on each side of the square; the connection of the subfactor of level `k` is the part on the component of the corners `(0, 1)`, `(0, 0)`, `(0, 0)`, `(1, 0)`. -/
noncomputable def connection (k : ℕ) :
    Cells (vertices k) (vertices k) (vertices k) (vertices k) := fun u w v' v =>
  if (square k).IsCell u w v' v then
    (if v = v' then exp (2 * Real.pi * I / (3 * (k + 3))) else 0) -
      exp (-(Real.pi * I / (3 * (k + 3)))) * boltzmann k u v v' w
  else 0

end Published5.SuThree
