/-
The exponent of the asymptotics of quantum 6j-symbols at roots of unity.
-/
import Canon.Published.SixJ.EdgeSums
import Canon.Published.SixJ.PhaseFunction

/-!
# The exponent of quantum `6j`-symbols

Consider quantum `6j`-symbols at `q = exp (π i / r)` whose labels `r l₀, …, r l₅` grow with `r`. By
Racah's formula such a symbol is the product of four triangle coefficients, one for each face of a
tetrahedron with the labels on its edges, and of an alternating sum. All these factors grow or decay
exponentially. Their exponents add up to the *total phase function*, and its value at the saddle
point is the *exponent* `c` of the symbols: for large `r` they behave like the real part of
`exp (r c)`, up to factors of polynomial growth.

If `2 π l` are the edge lengths of a spherical tetrahedron, then `c` is `i (∑ θₑ lₑ + V / π)`, where
`θ` are the exterior dihedral angles and `V` is the volume.

## Main definitions

* `Published.SixJ.triangleExponent a b c`: the exponent of a triangle coefficient.
* `Published.SixJ.totalPhase l w`: the total phase function.
* `Published.SixJ.IsExponent l c`: `c` is the exponent of the `6j`-symbols.
-/

noncomputable section

namespace Published.SixJ

/-- The *exponent of the triangle coefficients* of the labels `r a`, `r b`, `r c`: half of
`S (-a + b + c) + S (a - b + c) + S (a + b - c) - S (a + b + c)`, where `S` is the log-sine
integral. Up to a factor of polynomial growth the coefficient at `q = exp (π i / r)` is the
exponential of `r` times this number.

See more: standard notion (triangle coefficient of Racah's formula at a root of unity) -/
def triangleExponent (a b c : ℝ) : ℂ :=
  (logSineIntegral (-a + b + c) + logSineIntegral (a - b + c) + logSineIntegral (a + b - c) -
    logSineIntegral (a + b + c)) / 2

/-- The *total phase function* of the quantum `6j`-symbols with the labels `r l₀, …, r l₅`: the
exponent of the summand with the index `r w` in Racah's sum, together with the exponents of the
triangle coefficients of the four faces. The bounds of the sum are the face sums and, with `1`, the
quadrilateral sums. The integral of `log sin (π u)` from `0` to `1` occurs because the factorial in
the numerator of the summand is written as a factorial in its denominator.

See more: standard notion (exponent of Racah's formula at a root of unity)
Convention: the edges `i` and `i + 3` are opposite and the edges `0`, `1`, `2` form a face. -/
def totalPhase (l : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  phaseFunction (faceSum l) (Fin.snoc (quadSum l) 1) w + logSineIntegral 1 +
    triangleExponent (l 0) (l 1) (l 2) + triangleExponent (l 0) (l 4) (l 5) +
      triangleExponent (l 3) (l 1) (l 5) + triangleExponent (l 3) (l 4) (l 2)

/-- The complex number `c` is the *exponent of the quantum `6j`-symbols* with the labels
`r l₀, …, r l₅`: the value of the total phase function at the saddle point.

See more: standard notion (Y. Taylor and C. Woodward, 6j symbols for U_q(sl_2) and non-Euclidean tetrahedra)
Convention: the signs of Racah's sum are written `exp (π i z)`; with `exp (-π i z)` the exponent is the complex conjugate. -/
def IsExponent (l : Fin 6 → ℝ) (c : ℂ) : Prop :=
  ∃ w, IsPhaseSaddle (faceSum l) (Fin.snoc (quadSum l) 1) w ∧ totalPhase l w = c

end Published.SixJ
