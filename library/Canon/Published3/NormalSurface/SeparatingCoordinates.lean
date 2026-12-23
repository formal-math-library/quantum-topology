/-
The normal surface that separates two sets of corners.
-/
import Canon.NormalSurfaces.Counting

/-!
# Coordinates of a separating surface

Choose some corners of every tetrahedron of a glued space.  The surface that separates them from
the other corners meets each tetrahedron in one disc or in none.

## Main definitions

* `Published3.separatingCoordinates P`: its normal coordinates.
-/

namespace Published3

/-- The **normal coordinates of the surface that separates** the corners in `P` from the other
ones.  In a tetrahedron with corners of both kinds there is one disc, the triangle or the square
with the corners in `P` on one side and the others on the other side, and in a tetrahedron with
corners of one kind there is none.

See more: standard textbooks
Convention: the seven types of discs are numbered as in `NormalSurfaces.HasNormalCoordinates`. -/
def separatingCoordinates {n : ℕ} (P : Fin n → Finset (Fin 4)) (p : Fin n × Fin 7) : ℕ :=
  if NormalSurfaces.discSide p.2 = P p.1 ∨ NormalSurfaces.discSide p.2 = (P p.1)ᶜ then 1 else 0

end Published3
