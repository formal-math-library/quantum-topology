import Canon.Grid.Complex
import Canon.Grid.State
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Defs

/-!
# The grid complex with values in the place of the variables

The differential of the grid complex of a grid diagram counts the empty rectangles, each with the
variables `U_i` of the decorations in it.  The variables can be replaced by elements of a ring.
With one in the place of all variables the decorations play no role, and the differential counts all
empty rectangles.

## Main definition

* `Published3.Grid.rectangleDifferential G u`: the differential with `u i` in the place of `U_i`.
-/

namespace Published3.Grid

/-- The differential of the **grid complex** of the grid diagram `G` over the field with two
elements, with elements `u i` of a commutative algebra `R` in the place of the variables `U_i`.  It
is linear over `R`, and on a grid state `x` it is the differential of the grid complex, with `u i`
put for `U_i` in the coefficients: the sum of the states at which the empty rectangles that start at
`x` end, each times the product of the `u i` for which the rectangle contains the `O` of the column
`i`.  The complex of the source is the case of the variables themselves.

See more: most-combinatorial-link-floer p.3
See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: the source has the variables only; other values, such as `u i = 1`, give the complex that arises from it by a change of rings. -/
noncomputable def rectangleDifferential {n : ℕ} (G : Grid.Diagram n) {R : Type*} [CommRing R]
    [Algebra (ZMod 2) R] (u : Fin n → R) : (Grid.State n →₀ R) →ₗ[R] (Grid.State n →₀ R) :=
  Finsupp.linearCombination R fun x =>
    (G.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1)).mapRange (MvPolynomial.aeval u)
      (map_zero _)

end Published3.Grid
