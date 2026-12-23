/-
The Beltrami coefficient of a metric of the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Beltrami coefficient of a metric

A metric `E dx² + 2 F dx dy + G dy²` of a plane domain is `c |dz + μ dz̄|²` for one positive
function `c` and one function `μ` with `|μ| < 1`. A map is conformal for the metric if it solves the
Beltrami equation with the coefficient `μ`, which is how isothermal coordinates are found.

## Main definition

* `Published3.beltramiCoefficient E F G`: the value of `μ` at a point.
-/

namespace Published3

open Complex

/-- The **Beltrami coefficient**, or complex dilatation, of the positive definite quadratic form
`E x² + 2 F x y + G y²` of the plane is the complex number
`(E - G + 2 i F) / (E + G + 2 √(E G - F²))`.

Original citation: Ahlfors, Lectures on Quasiconformal Mappings.
See more: Druţu–Kapovich, Geometric Group Theory; Lyubich, Conformal Geometry and Dynamics of Quadratic
Polynomials
Original citation: Imayoshi, Taniguchi, An Introduction to Teichmüller Spaces.
See more: Druţu–Kapovich, Geometric Group Theory
Convention: for a form that is not positive definite the formula has no meaning; the square root of a negative number is zero, and so is a quotient by zero. -/
noncomputable def beltramiCoefficient (E F G : ℝ) : ℂ :=
  (E - G + 2 * I * F) / (E + G + 2 * √(E * G - F ^ 2) : ℝ)

end Published3
