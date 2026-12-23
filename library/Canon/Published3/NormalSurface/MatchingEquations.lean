/-
The matching equations of a gluing of tetrahedra.
-/
import Canon.Published3.NormalSurface.PieceCoordinates
import Mathlib.Data.Matrix.Mul

/-!
# The matching equations

The coordinates of a normal or octagonal almost normal surface satisfy one linear equation for each
corner of each glued face: on both sides of the face the surface has equally many arcs around that
corner.

## Main definition

* `Published3.NormalSurface.matchingEquations g`: the matrix of the matching equations of a gluing
  of tetrahedra.
-/

namespace Published3.NormalSurface

variable {τ : Type*} [DecidableEq τ]

/-- The **matching equations** of a gluing of tetrahedra, as a matrix of integers with a row for
each corner `b` of each face `f`.  In this row the coefficient of a type of pieces is the number of
arcs around `b` in which one piece of this type meets `f`, minus the number of its arcs around the
same corner in the face to which `f` is glued.

See more: lackenby-algorithms-3-manifold-theory p.13; hass-lagarias-pippenger-complexity p.11
Convention: with three octagons besides the triangles and squares; each pair of glued faces gives its equations twice, once from each side. -/
def matchingEquations (g : TetrahedralGluing τ) :
    Matrix {c : (τ × Fin 4) × Fin 4 // c.2 ≠ c.1.2} (τ × Fin 10) ℤ :=
  .of fun ⟨(f, b), _⟩ k =>
    arcCount (Pi.single k 1) f.1 f.2 b -
      arcCount (Pi.single k 1) (g.partner f).1 (g.partner f).2 (g.vertexMap f b)

end Published3.NormalSurface
