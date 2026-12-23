import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open

/-!
# The even wheels

The `2n`-wheel `ω₂ₙ`, an open Jacobi diagram: a cycle of `2n` trivalent vertices with one leg
at each vertex.
-/

namespace JacobiDiagram

/-- The `2n`-wheel `ω₂ₙ`: the open Jacobi diagram with `2n` trivalent vertices joined in one
cycle, each vertex adjacent to the next one modulo `2n`, and with one leg attached at each vertex.
It is the wheel `JacobiDiagram.wheel` with `2n` spokes: at the vertex `v` the three half-edges are,
in their cyclic order, the one to the leg `v`, the one to the next vertex and the one to the
previous vertex. For `n = 1` the two vertices are joined by a double edge.

See more: bar-natan-le-thurston-wheels p.5
See more: chmutov-duzhin-kontsevich-integral p.11
Convention: the vertices are numbered from `0`; for `n = 0`, outside the source's range `n ≥ 1`, it is the empty diagram. -/
def evenWheel (n : ℕ) : JacobiDiagram (.twist 0) Unit :=
  wheel (2 * n)

end JacobiDiagram
