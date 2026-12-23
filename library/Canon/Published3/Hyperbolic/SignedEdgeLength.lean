/-
The signed lengths of the edges of a hyperbolic tetrahedron in terms of its dihedral angles.
-/
import Canon.Published3.Hyperbolic.DihedralGram
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Signed edge lengths of a hyperbolic tetrahedron

The dihedral angles of a hyperbolic tetrahedron determine the lengths of its edges, by way of the
Gram matrix of the normals of its faces. The formula gives a signed length, which changes its sign
with the angle at the edge.

## Main definition

* `Published3.signedEdgeLength α k`: the signed length of the edge `k`.
-/

noncomputable section

namespace Published3

open Real

/-- The **signed length of the edge** `k` of a hyperbolic tetrahedron with the dihedral angles `α`,
computed from its Gram matrix `G`: the number
`log ((c i j + sin (α k) * √(-det G)) / √(c i i * c j j))`, where `c` are the cofactors of `G` and
`i` and `j` are the vertices at the ends of the edge. The row `i` of `G` belongs to the face that is
opposite to the vertex `i`.

See more: standard notion (edge lengths of a hyperbolic tetrahedron from the cofactors of its Gram matrix)
Convention: the edges `0, …, 5` join the pairs of vertices `23`, `13`, `03`, `01`, `02`, `12`; both ends are in the hyperbolic space, or both are outside and truncated, and then the length is that of the part between the truncation faces; the formula is taken for any six real numbers. -/
def signedEdgeLength (α : Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  let G := dihedralGram α
  let i := ![2, 1, 0, 0, 0, 1] k
  let j := ![3, 3, 3, 1, 2, 2] k
  log ((G.adjugate i j + sin (α k) * √(-G.det)) / √(G.adjugate i i * G.adjugate j j))

end Published3

end
