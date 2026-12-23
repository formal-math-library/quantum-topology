/-
The matrices of the half twists on the skeins of a ball with four marked points.
-/
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Half twists on the skeins with four ends

The skeins in a ball with four marked points on its boundary, the points of a four-punctured sphere,
have the two crossingless diagrams as a basis: one joins the first point to the second and the third
to the fourth, the other one joins the second point to the third and the first to the fourth.  A
half twist of two neighbouring points adds a crossing to each of them, and Kauffman's bracket
expands the results in the same basis.

## Main definitions

* `Published3.Skein.halfTwistMatrix A middle`: the matrix of a half twist.
-/

namespace Published3.Skein

/-- The matrix by which a half twist of two neighbouring points among four acts on the two
crossingless diagrams `u₁`, `u₂` with these end points, where `u₁` joins the first two points and
the last two, and `u₂` joins the two middle points and the two outer ones.  The crossing is expanded
as `A + A⁻¹ e`, with a cup and a cap at the two points for `e`, and a circle has the value
`-A² - A⁻²`:

* for `middle = false` the first two points are twisted, `u₁ ↦ -A⁻³ u₁` and `u₂ ↦ A⁻¹ u₁ + A u₂`;
* for `middle = true` the two middle points are twisted, `u₁ ↦ A u₁ + A⁻¹ u₂` and `u₂ ↦ -A⁻³ u₂`.

See more: ohtsuki-problems-invariants p.95
See more: ohtsuki-problems-invariants p.95
Convention: this is the action of the generators `σ₁` and `σ₂` on the source's module with four upper and no lower points, in the basis of its crossingless diagrams; columns hold the images. -/
def halfTwistMatrix {R : Type*} [CommRing R] (A : Rˣ) (middle : Bool) : Matrix (Fin 2) (Fin 2) R :=
  if middle then !![(A : R), 0; ((A⁻¹ : Rˣ) : R), -((A⁻¹ : Rˣ) : R) ^ 3]
  else !![-((A⁻¹ : Rˣ) : R) ^ 3, ((A⁻¹ : Rˣ) : R); 0, (A : R)]

end Published3.Skein
