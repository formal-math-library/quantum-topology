/-
The weight of a face of a coloured triangulation in the Turaev–Viro state sum of Kauffman and Lins.
-/
import Canon.TuraevViro.Colouring
import Canon.TuraevViro.Coefficient

/-!
# The weight of a face of a coloured triangulation

In the Turaev–Viro state sum in the form of Kauffman and Lins, a colouring `c` of the edges of a
triangulation gives every face `f` the weight `|f|_c`, the trihedral coefficient of the colours of
the three edges of `f`; the state sum divides by the product of these weights.

## Main definitions

* `TuraevViro.GluedTetrahedra.trihedralFaceWeight`: the weight `|f|_c`.
-/

namespace TuraevViro

namespace GluedTetrahedra

variable {K : Type*} [Field K]

/-- The weight `|f|_c` of a face `f` of a triangulation `T` by glued tetrahedra under a colouring
`c` of its edges, at the unit `A` of the field `K`: the trihedral coefficient of the triple
`(c(e₁), c(e₂), c(e₃))` of the colours of the three edges `e₁, e₂, e₃` of `f`.

See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the three edges are read off the first side of the face (the second side has the same edges, and the coefficient does not depend on their order); the quantum integers are taken at `q = A ^ 2`, `A` any unit; for a colouring that is not admissible the formula of `theta` is kept. -/
def trihedralFaceWeight {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (A : Kˣ)
    (c : T.Edge → ℕ) (f : T.Face) : K :=
  theta A (T.sideColours c (T.side (f, false))).1 (T.sideColours c (T.side (f, false))).2.1
    (T.sideColours c (T.side (f, false))).2.2

end GluedTetrahedra

end TuraevViro
