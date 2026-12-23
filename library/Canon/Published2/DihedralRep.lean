/-
The standard representation of the dihedral group of order six.
-/
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic

/-!
# The standard representation of the dihedral group of order six

The dihedral group of order six is the symmetry group of a regular triangle. It acts on the plane of
the triangle, with the centre as origin, and in the basis of the vectors to two vertices its
elements have integer matrices. The same matrices give a representation over every commutative ring.

## Main definitions

* `Published2.DihedralRep.standardMatrix`: the integer matrices.
* `Published2.DihedralRep.standardRep k`: the representation over `k`.
-/

namespace Published2.DihedralRep

/-- The **matrices of the symmetries of a regular triangle** in the basis of the vectors `v₀`, `v₁`
from its centre to two vertices. The vector to the third vertex is `-v₀ - v₁`. The rotation `r 1`
sends `v₀` to `v₁` and `v₁` to `-v₀ - v₁`, and the reflection `sr 0` exchanges `v₀` and `v₁`.

Original citation: Serre, Linear Representations of Finite Groups.
See more: standard notion (Etingof et al., Introduction to representation theory, arXiv:0901.0827, Section 3.3)
Convention: the columns of a matrix are the images of the basis vectors. -/
def standardMatrix : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun
    | .r i => !![0, -1; 1, -1] ^ i.val
    | .sr i => !![0, 1; 1, 0] * !![0, -1; 1, -1] ^ i.val
  map_one' := by decide
  map_mul' := by decide

/-- The **standard representation of the dihedral group of order six** over a commutative ring `k`,
of rank two: the symmetries of a regular triangle act on column vectors by their integer matrices.
Over the complex numbers it is the irreducible representation of degree two.

Original citation: Serre, Linear Representations of Finite Groups.
See more: standard notion (Etingof et al., Introduction to representation theory, arXiv:0901.0827, Section
3.3) -/
def standardRep (k : Type*) [CommRing k] : Representation k (DihedralGroup 3) (Fin 2 → k) where
  toFun g := Matrix.toLin' ((Int.castRingHom k).mapMatrix (standardMatrix g))
  map_one' := by rw [map_one, map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul, Matrix.toLin'_mul]; rfl

end Published2.DihedralRep
