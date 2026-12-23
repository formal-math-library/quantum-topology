/-
The variable `A = v^{1/2}` of the field of rational functions in which quantum invariants of
links take their values.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The variable `A = v^{1/2}` as a rational function

Coloured Jones polynomials of framed links with colours in the representation ring over `ℚ(v)`
take their values in the field `ℚ(v^{1/2})`: a twist of the framing multiplies them by a power of
`v^{1/2}`.  This file names the variable `A = v^{1/2}` of that field, the field `ℚ(A)` of
rational functions in one variable; it is the variable of the Kauffman bracket.

## Main definitions

* `WRT.bracketVariable`: the variable `A` as a unit of `ℚ(A)`.
-/

namespace WRT

/-- The variable `A = v^{1/2}`, the variable of the Kauffman bracket, as a unit of the field
`ℚ(A)` of rational functions in one variable over `ℚ`.  In the notation of the quantum group,
`A² = v = q^{1/2}` and `A⁴ = q`. -/
noncomputable def bracketVariable : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

end WRT
