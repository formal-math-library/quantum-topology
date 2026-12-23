/-
The potential functions of the surgeries on the figure-eight knot.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.PNat.Basic

/-!
# Potential functions of surgeries on the figure-eight knot

The quantum invariant of the 3-manifold given by surgery with slope `p/q` on the figure-eight knot
is a sum of exponentials.  In the limit of large level its growth is governed by a function of two
complex variables, whose critical value is the complex volume of the manifold.

## Main definition

* `Published3.figureEightSurgeryPotential p q ε`: the two functions `V⁺` and `V⁻` for the slope
  `p/q`.
-/

open Complex

namespace Published3

/-- The integer `p'` with `-q < p' ≤ 0` for which `p p' - 1` is a multiple of `q`; the integers
`p` and `q` are meant to be coprime. -/
def slopeInverse (p : ℤ) (q : ℕ+) : ℤ :=
  -(((-p : ℤ) : ZMod q)⁻¹.val : ℤ)

/-- The *potential functions* `V⁺` and `V⁻` of the surgery with slope `p/q` on the figure-eight
knot, functions of two complex variables `x` and `y`:
`V^±(x, y) = (-p x² ± 2πx)/q - 2πx + 4xy - Li₂(e^{-2i(y+x)}) + Li₂(e^{2i(y-x)}) - p'π²/q`,
where `-q < p' ≤ 0` and `p p' ≡ 1` modulo `q`.

See more: wong-yang-volume-conjecture-hyperbolic p.15
Convention: `p` and `q` are coprime and `q ≥ 1`; the sign `ε` is `1` for `V⁺` and `-1` for `V⁻`; the formula is used for all `x` and `y`, `Li₂` being the principal branch. -/
noncomputable def figureEightSurgeryPotential (p : ℤ) (q : ℕ+) (ε : ℤˣ) (x y : ℂ) : ℂ :=
  (-p * x ^ 2 + (ε : ℤ) * (2 * Real.pi * x)) / q - 2 * Real.pi * x + 4 * x * y -
      dilog (exp (-2 * I * (y + x))) + dilog (exp (2 * I * (y - x))) -
    slopeInverse p q * Real.pi ^ 2 / q

end Published3
