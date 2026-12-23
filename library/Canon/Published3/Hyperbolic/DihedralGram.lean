/-
The Gram matrix of the dihedral angles of a tetrahedron.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Gram matrix of six dihedral angles

The unit normals of the four faces of a tetrahedron have scalar products given by the cosines of
the dihedral angles.  So their Gram matrix is a function of the six angles.

## Main definition

* `Published3.dihedralGram α`: the Gram matrix of a tetrahedron with the dihedral angles `α`.
-/

noncomputable section

open Real

namespace Published3

/-- The **Gram matrix** of a tetrahedron with the dihedral angles `α`: its entry at two different
faces is `-cos` of the angle between them, and it is `1` on the diagonal.

See more: standard notion (Gram matrix of a tetrahedron with given dihedral angles)
Convention: the angles `α 0, …, α 5` belong to the pairs of faces `01`, `02`, `12`, `23`, `13`, `03`, as for the truncated tetrahedra of the library; the matrix is formed for any real numbers. -/
def dihedralGram (α : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -cos (α 0), -cos (α 1), -cos (α 5);
    -cos (α 0), 1, -cos (α 2), -cos (α 4);
    -cos (α 1), -cos (α 2), 1, -cos (α 3);
    -cos (α 5), -cos (α 4), -cos (α 3), 1]

end Published3

end
