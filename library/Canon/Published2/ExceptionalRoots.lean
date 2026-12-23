/-
The roots of the exceptional Lie superalgebras in coordinates.
-/
import Canon.Published2.ClassicalRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# Roots of the exceptional Lie superalgebras in coordinates

The even part of the exceptional Lie superalgebra `G(3)` is `G₂ × sl(2)`, and that of `F(4)` is
`so(7) × sl(2)`.  The roots are written by three vectors `e_1`, `e_2`, `e_3` that belong to the
first factor and a vector `d` that belongs to `sl(2)`.

## Main definitions

* `Published2.ExceptionalRoots.gThreeEven e d`, `Published2.ExceptionalRoots.gThreeOdd e d`: the
  even and the odd roots of `G(3)`.
* `Published2.ExceptionalRoots.gThreeSimple e d`: the distinguished simple roots of `G(3)`.
* `Published2.ExceptionalRoots.fFourEven e d`, `Published2.ExceptionalRoots.fFourOdd e d`: the even
  and the odd roots of `F(4)`.
* `Published2.ExceptionalRoots.fFourSimple e d`: the distinguished simple roots of `F(4)`.
-/

namespace Published2.ExceptionalRoots

open ClassicalRoots

variable {M : Type*} [AddCommGroup M]

/-- The **even roots of `G(3)`**: the roots `e_i - e_j`, with `i ≠ j`, and `±e_i` of `G₂` and the
roots `±2d` of `sl(2)`.

See more: standard textbooks
Convention: the three vectors `e_i` are short roots of `G₂` with sum zero; for other vectors the set is whatever the formulas give. -/
def gThreeEven (e : Fin 3 → M) (d : M) : Set M :=
  typeA e ∪ {x | ∃ i, ∃ s : ℤˣ, x = s • e i} ∪ {x | ∃ s : ℤˣ, x = s • (2 • d)}

/-- The **odd roots of `G(3)`**: the vectors `±d` and `±e_i ± d`, where the two signs are chosen
independently.

See more: standard textbooks
Convention: the three vectors `e_i` are short roots of `G₂` with sum zero; for other vectors the set is whatever the formulas give. -/
def gThreeOdd (e : Fin 3 → M) (d : M) : Set M :=
  {x | ∃ s : ℤˣ, x = s • d} ∪ {x | ∃ i, ∃ s t : ℤˣ, x = s • e i + t • d}

/-- The **distinguished simple roots of `G(3)`**: the roots `d + e_1`, `e_2` and `e_3 - e_2`, of
which only the first is odd.

See more: standard textbooks
Convention: the three vectors `e_i` are short roots of `G₂` with sum zero and are numbered from 0. -/
def gThreeSimple (e : Fin 3 → M) (d : M) : Fin 3 → M :=
  ![d + e 0, e 1, e 2 - e 1]

/-- The **even roots of `F(4)`**: the roots `±e_i ± e_j`, with `i ≠ j`, and `±e_i` of `so(7)` and
the roots `±d` of `sl(2)`.

See more: standard textbooks -/
def fFourEven (e : Fin 3 → M) (d : M) : Set M :=
  typeB e ∪ {x | ∃ s : ℤˣ, x = s • d}

variable [Module ℚ M]

/-- The **odd roots of `F(4)`**: the vectors `(±e_1 ± e_2 ± e_3 ± d) / 2`, where the four signs are
chosen independently.

See more: standard textbooks -/
def fFourOdd (e : Fin 3 → M) (d : M) : Set M :=
  {x | ∃ (s : Fin 3 → ℤˣ) (t : ℤˣ), x = (1 / 2 : ℚ) • (∑ i, s i • e i + t • d)}

/-- The **distinguished simple roots of `F(4)`**: the roots `(e_1 + e_2 + e_3 + d) / 2`, `-e_1`,
`e_1 - e_2` and `e_2 - e_3`, of which only the first is odd.

See more: standard textbooks
Convention: the vectors `e_i` are numbered from 0. -/
def fFourSimple (e : Fin 3 → M) (d : M) : Fin 4 → M :=
  ![(1 / 2 : ℚ) • (∑ i, e i + d), -e 0, e 0 - e 1, e 1 - e 2]

end Published2.ExceptionalRoots
