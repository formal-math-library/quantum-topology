/-
Functions of bounded degree on the Boolean cube.
-/
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The degree of functions on the Boolean cube

A function on the cube `{0, 1}^ι` with values in a commutative ring has degree at most `d` when it
is the restriction of a polynomial of total degree at most `d` in the coordinates.

## Main definitions

* `Published2.BooleanCube.degreeLE ι R d`: the submodule of the functions of degree at most `d`.
-/

namespace Published2.BooleanCube

/-- The **functions of degree at most `d` on the Boolean cube** `{0, 1}^ι`, with values in the
commutative ring `R`: the restrictions to the cube of the polynomials of total degree at most `d`
in the coordinates. A coordinate `true` of a point of the cube counts as the number `1` and `false`
as `0`. These functions form a submodule of the module of all functions on the cube.

See more: standard textbooks
Convention: the textbooks take real functions of `n` coordinates, often with the values `1` and `-1` for these; an affine change of each coordinate, which keeps the degree of polynomials, gives `0` and `1`, and then any ring and any set of coordinates are allowed. -/
noncomputable def degreeLE (ι R : Type*) [CommRing R] (d : ℕ) : Submodule R ((ι → Bool) → R) :=
  (MvPolynomial.restrictTotalDegree ι R d).map
    (LinearMap.funLeft R R (fun (x : ι → Bool) (i : ι) => if x i then (1 : R) else 0) ∘ₗ
      MvPolynomial.evalₗ R ι)

end Published2.BooleanCube
