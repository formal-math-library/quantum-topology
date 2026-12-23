/-
The index of the extended Haagerup subfactor.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The index of the extended Haagerup subfactor

## Main definitions

* `Published2.ExtendedHaagerup.index`: the index of the extended Haagerup subfactor, about `4.377`.
-/

namespace Published2.ExtendedHaagerup

/-- The index of the extended Haagerup subfactor, the number
`8/3 + (2/3) Re ∛((13/2) (-5 - 3i√3))`, which is about `4.377`.

See more: jones-morrison-snyder-index-5 p.21
See more: jones-morrison-snyder-index-5 p.4
Convention: the cube root is the principal one, whose argument is a third of the argument in `(-π, π]`; the source leaves the choice open, and this is the one with its approximate value. -/
noncomputable def index : ℝ :=
  8 / 3 + 2 / 3 * (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re

end Published2.ExtendedHaagerup
