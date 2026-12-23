import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

namespace QuantumSl2

open Complex

/-- For every `r : ℕ`, the unit `q` has the value `e^{π√−1/r}` (at `r = 0` the exponent is
`0` by the field division by zero).
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qRootUnit_val (r : ℕ) : ((qRootUnit r : ℂˣ) : ℂ) = exp (Real.pi * I / r) := by
  rw [qRootUnit, Units.val_mk0, qPow, mul_one]

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 0` the bracket
`{x} = q^x − q^{−x}` is `0` for every `x`, since `q^x = 1` there.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qBracket_zero_left (x : ℂ) : qBracket 0 x = 0 := by
  simp only [qBracket, qPow, Nat.cast_zero, div_zero, exp_zero, sub_self]

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 0` the unit `q`
is `1`.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qRootUnit_zero_val : ((qRootUnit 0 : ℂˣ) : ℂ) = 1 := by
  rw [qRootUnit_val, Nat.cast_zero, div_zero, exp_zero]

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 1` the unit `q`
is `e^{π√−1} = −1`.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qRootUnit_one_val : ((qRootUnit 1 : ℂˣ) : ℂ) = -1 := by
  rw [qRootUnit_val, Nat.cast_one, div_one, exp_pi_mul_I]

end QuantumSl2
