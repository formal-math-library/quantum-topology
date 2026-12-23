import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsBandEuler
import Canon.Other.Proofs.TQFT.Pants

/-!
# The Euler characteristic of the pair of pants

Both pairs of pants are the band `e⁻¹ ≤ ‖z² - 1‖ ≤ e`, of Euler characteristic `-1`.

## Main results

* `hasEulerChar_pantsMul`, `hasEulerChar_pantsComul`.
-/

noncomputable section

namespace Canon.TQFT

/-- The pair of pants from two circles to one has Euler characteristic `-1`. -/
theorem hasEulerChar_pantsMul : HasEulerChar pantsMul.carrier (-1) :=
  hasEulerChar_pantsBand

/-- The pair of pants from one circle to two has Euler characteristic `-1`. -/
theorem hasEulerChar_pantsComul : HasEulerChar pantsComul.carrier (-1) :=
  hasEulerChar_pantsBand

end Canon.TQFT

end
