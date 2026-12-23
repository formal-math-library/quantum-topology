import Canon.Published.SixJ.EdgeSums
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic

/-!
# The saddle point of Racah's sum

Racah's formula writes the `6j`-symbol with the labels `n l₀, …, n l₅` as an alternating sum over
`n z` of quotients of factorials, with the face sums and the quadrilateral sums of the labels as
bounds. By Stirling's formula the summand grows like `exp (n S(z))`, and the critical points of `S`
govern the asymptotics of Ponzano and Regge. They are the solutions of the equation

`(z - T₀) (z - T₁) (z - T₂) (z - T₃) = -z (Q₁ - z) (Q₂ - z) (Q₃ - z)`,

which is quadratic, because `T₀ + T₁ + T₂ + T₃ = Q₁ + Q₂ + Q₃`.

## Main definitions

* `Published.SixJ.saddlePolynomial l`: the quadratic polynomial.
* `Published.SixJ.IsSaddlePoint l z`: `z` is its root in the upper half plane.
-/

noncomputable section

namespace Published.SixJ

open Polynomial

/-- The *saddle point polynomial* of six numbers `l₀, …, l₅` on the edges of a tetrahedron:
`(z - T₀) (z - T₁) (z - T₂) (z - T₃) + z (Q₁ - z) (Q₂ - z) (Q₃ - z)`, where `T` are the face sums
and `Q` the quadrilateral sums. It is quadratic, and its roots are the critical points of the
exponent of Racah's sum.

See more: standard notion (saddle points of Racah's sum for the 6j-symbol) -/
def saddlePolynomial {R : Type*} [CommRing R] (l : Fin 6 → R) : R[X] :=
  ∏ a, (X - C (faceSum l a)) + X * ∏ b, (C (quadSum l b) - X)

/-- The complex number `z` is the *saddle point* of six real edge lengths `l`: the root of the
saddle point polynomial in the upper half plane. A Euclidean tetrahedron has exactly one.

See more: standard notion (saddle points of Racah's sum for the 6j-symbol)
Convention: of the two complex conjugate roots the one with positive imaginary part is taken. -/
def IsSaddlePoint (l : Fin 6 → ℝ) (z : ℂ) : Prop :=
  aeval z (saddlePolynomial l) = 0 ∧ 0 < z.im

end Published.SixJ
