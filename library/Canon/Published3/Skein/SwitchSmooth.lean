/-
The relators of the skein algebra of the torus.
-/
import Canon.Lemmas.EllipticHall.Lattice
import Mathlib.Algebra.FreeAlgebra

/-!
# The global switch and smooth relators

The skein algebra of the torus has a generator for every vector of `ℤ²`. The commutator of two
generators is a multiple of the generator of the sum of the vectors: all crossings of the two
curves are switched at once, and what remains is one curve, obtained by smoothing them all. These
relations present the algebra.

## Main definitions

* `Published3.switchSmoothRelator s x y`: the relator of the vectors `x` and `y`, an element of the
  free algebra.
-/

namespace Published3

/-- The **relator** of the vectors `x` and `y` in the presentation of the skein algebra of the torus
by the generators `P_x`, one for each vector of `ℤ²`, and the relations
`[P_x, P_y] = (s^d - s^(-d)) P_(x+y)`, where `d = det (x, y)` is the signed number of crossings of
the two curves.

See more: morton-samuelson-homflypt-skein-algebra p.5
Convention: the relator is the left side minus the right side, in the free algebra over a commutative ring with a unit `s`. -/
def switchSmoothRelator {K : Type*} [CommRing K] (s : Kˣ) (x y : ℤ × ℤ) : FreeAlgebra K (ℤ × ℤ) :=
  FreeAlgebra.ι K x * FreeAlgebra.ι K y - FreeAlgebra.ι K y * FreeAlgebra.ι K x -
    (((s ^ EllipticHall.det x y : Kˣ) : K) - ((s ^ (-EllipticHall.det x y) : Kˣ) : K)) •
      FreeAlgebra.ι K (x + y)

end Published3
