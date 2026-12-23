import Canon.Topology.Knot.TriplyGraded.ShuffleRecursion
import Mathlib.Data.ZMod.Basic

namespace TriplyGraded.ShuffleRecursionWideningProbe

/-- The print has `P_{v,w}(a, t)` among rational functions over a field that it does not name; the
definition allows any commutative ring. In `ZMod 2`, at `a = t = 1`, `v = (1, 0, 1)` and `w = (1)`,
the coefficient is the product of its two factors `t^{ℓ(i) + m(i)} + a` at the two ones of `v`, each
`1 + 1 = 0`: its value is `0`. Over a field of characteristic `0` the same factors are `2` and the
value is `4`. -/
theorem shuffleCoeff_zmod_two :
    TriplyGraded.shuffleCoeff (1 : ZMod 2) 1 [true, false, true] [true] rfl = 0 := by
  decide

/-- The ring of `shuffleCoeff_zmod_two`, `ZMod 2`, is no field of characteristic `0`, since `2 = 0`
there. It is a field, and the print names neither its field nor a characteristic: so this example does
not show `ZMod 2` to lie outside the print's setting. That a ring outside it is allowed rests on
`ZMod 4` (`shuffleCoeff_zmod_four`, `two_ne_zero_and_two_mul_two_eq_zero_zmod_four`). -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  exact absurd (CharZero.cast_injective (R := ZMod 2) (show ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)
    from rfl)) (by decide)

/-- In `ZMod 4`, at the same `a = t = 1`, `v = (1, 0, 1)` and `w = (1)`, each of the two factors
`t^{ℓ(i) + m(i)} + a` is `1 + 1 = 2`, which is not `0` there
(`two_ne_zero_and_two_mul_two_eq_zero_zmod_four`), and their product, the coefficient, is `2 * 2 =
0`. In a field, of any characteristic, a product of two non-zero factors is not `0`. -/
theorem shuffleCoeff_zmod_four :
    TriplyGraded.shuffleCoeff (1 : ZMod 4) 1 [true, false, true] [true] rfl = 0 := by
  decide

/-- The ring of `shuffleCoeff_zmod_four`, `ZMod 4`, lies outside the print's setting whatever its
field: `2` is a non-zero element whose square is `0`, so `ZMod 4` embeds in no field. -/
theorem two_ne_zero_and_two_mul_two_eq_zero_zmod_four :
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 := by
  decide

end TriplyGraded.ShuffleRecursionWideningProbe
