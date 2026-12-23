/-
The matrix of the gluing equations of an ideal triangulation.
-/
import Canon.KnotResurgence.CuspLoop
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The matrix of the gluing equations

The gluing equations of an ideal triangulation are linear in the logarithms of the three parameters
of every tetrahedron.  There is one equation for every edge and one for every peripheral curve.

## Main definitions

* `Published2.GluingMatrix.gluingMatrix`: the coefficients of the equations.
-/

namespace Published2.GluingMatrix

open TuraevViro

variable {M ι : Type*} [TopologicalSpace M]

/-- The matrix of the gluing equations of an ideal triangulation and a family of curves on its
cusps. The column of the parameter `j` of the tetrahedron `t` tells, at an edge of the
triangulation, how many edges of `t` with this parameter form it, and, at a curve, the signed number
of corners with this parameter that the curve cuts off.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: meant for oriented ideal triangulations, where the signs of the corners have a sense; the source has one cusp and one curve, a meridian for a knot complement; the parameters are numbered by `TuraevViro.TetEdge.parameterIndex`, and other quad types come from renumbering the vertices. -/
noncomputable def gluingMatrix (T : GluedTetrahedra M) (L : ι → T.CuspLoop) :
    Matrix (T.Edge ⊕ ι) (T.Tet × Fin 3) ℤ :=
  Matrix.of fun r x => r.elim (fun e => (T.edgeCount e x.1 x.2 : ℤ)) fun i =>
    (L i).cornerCount x.1 x.2

end Published2.GluingMatrix
