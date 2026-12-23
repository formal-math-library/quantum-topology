/-
The index of the Haagerup subfactor.
-/
import Mathlib.Analysis.Real.Sqrt

/-!
# The index of the Haagerup subfactor

## Main definitions

* `Published2.Haagerup.index`: the index of the Haagerup subfactor, about `4.303`.
-/

namespace Published2.Haagerup

/-- The index of the Haagerup subfactor, the number `(5 + √13) / 2`, which is about `4.303`.

See more: asaeda-haagerup-exotic-subfactors p.3
See more: jones-morrison-snyder-index-5 p.21 -/
noncomputable def index : ℝ := (5 + √13) / 2

end Published2.Haagerup
