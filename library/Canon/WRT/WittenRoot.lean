/-
The Kauffman bracket variable of the quantum `SU(2)` invariant of level `r`.
-/
import Canon.WRT.Invariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The root of unity of the quantum `SU(2)` invariant of level `r`

The quantum `SU(2)` invariant of level `r` is computed from Kauffman brackets at a primitive
`4r`-th root of unity.  This file fixes that root: `WRT.wittenRoot r`, the number
`-exp(πi/(2r))`, whose fourth power is `q = exp(2πi/r)`.  The normalisations of Kirby and Melvin
(`WRT.IsKirbyMelvinValue`) and of Witten (`WRT.IsWittenValue`) are both taken at this root.
-/

namespace WRT

/-- The variable `A = -exp(πi/(2r))` of the Kauffman bracket at which the quantum invariant of
level `r` of Kirby and Melvin is computed: it is a primitive `4r`-th root of unity with
`A⁴ = q = exp(2πi/r)`, and `-A = exp(πi/(2r))` is the fourth root `q^{1/4}` of the sources. -/
noncomputable def wittenRoot (r : ℕ) : ℂˣ :=
  Units.mk0 (-Complex.exp (Real.pi * Complex.I / (2 * r)))
    (neg_ne_zero.mpr (Complex.exp_ne_zero _))

end WRT
