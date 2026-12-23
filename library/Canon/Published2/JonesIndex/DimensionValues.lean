/-
The values that dimensions in C*-tensor categories can take.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The admissible values of the dimension

Jones found that the index of a subfactor, below `4`, is one of the numbers `4 cos² (π / n)`. Its
square root is the value of a closed loop in the Temperley–Lieb algebras that the subfactor gives
rise to, and, more generally, dimensions of nonzero objects of C*-tensor categories are restricted
in this way.

## Main definitions

* `Published2.JonesIndex.dimensionValues`: the set `{2 cos (π / n) | n = 3, 4, …} ∪ [2, ∞)`.
-/

namespace Published2.JonesIndex

/-- The set `{2 cos (π / n) | n = 3, 4, …} ∪ [2, ∞)` of the values that the dimension of a nonzero
object of a C*-tensor category with conjugates can take. The squares of its elements are the
admissible finite values of the index of a subfactor, `{4 cos² (π / n) | n = 3, 4, …} ∪ [4, ∞)`.

See more: muger-subfactors-categories-i p.12
See more: banica-principles-operator-algebras p.319 -/
def dimensionValues : Set ℝ :=
  {δ | ∃ n : ℕ, 3 ≤ n ∧ δ = 2 * Real.cos (Real.pi / n)} ∪ Set.Ici 2

end Published2.JonesIndex
