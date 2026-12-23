/-
Gluing matrices of lens spaces.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gluing matrices of lens spaces

A lens space is the union of two solid tori, glued along their boundary tori.  In the coordinates
`(l, m)` of a boundary torus, `l` running along the core of the solid torus and `m` around it, the
gluing map is given by an integer matrix.  It reverses the orientation, so that the determinant is
`-1`.

## Main definitions

* `Published2.LensSpace.GluingMatrix`: the gluing matrices `(a p; b q)`.
* `Published2.LensSpace.GluingMatrix.gluingMap`: how the matrix identifies the two boundary tori.
-/

namespace Published2.LensSpace

/-- The **gluing matrix** of a lens space `L(p, q)`: an integer matrix `(a p; b q)` of determinant
`-1`.  It says how the boundary tori of two solid tori are identified, see
`GluingMatrix.gluingMap`; the determinant is `-1` because the identification reverses the
orientation of the tori.

See more: frohman-gelca-torus p.9
Convention: the columns are the images of the longitude `(1, 0)` and of the meridian `(0, 1)` of the first solid torus; `p = 0` and `q = 0`, which the source leaves out, are allowed. -/
@[ext]
structure GluingMatrix where
  /-- The matrix `(a p; b q)`. -/
  toMatrix : Matrix (Fin 2) (Fin 2) ℤ
  /-- The identification of the boundary tori reverses the orientation. -/
  det_toMatrix : toMatrix.det = -1

/-- The **gluing map** of a lens space with the gluing matrix `(a p; b q)`: the point `(l, m)` of
the boundary torus of the first solid torus is glued to the point `(l ^ a m ^ p, l ^ b m ^ q)` of
the boundary torus of the second.  On both tori the first coordinate runs along the core of the
solid torus and the second one around it.  So a closed curve that runs `x` times along the core of
the first solid torus and `y` times around it runs `a x + p y` times along the core of the second
one and `b x + q y` times around it.

See more: frohman-gelca-torus p.9 -/
noncomputable def GluingMatrix.gluingMap (g : GluingMatrix) (x : Circle × Circle) : Circle × Circle :=
  (x.1 ^ g.toMatrix 0 0 * x.2 ^ g.toMatrix 0 1, x.1 ^ g.toMatrix 1 0 * x.2 ^ g.toMatrix 1 1)

end Published2.LensSpace
