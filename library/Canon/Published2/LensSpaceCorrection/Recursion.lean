/-
The correction terms of lens spaces.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# The correction terms of lens spaces

Ozsváth and Szabó attach a rational number `d(Y, s)` to a rational homology 3-sphere `Y` and a
`Spin^c` structure `s`. The `Spin^c` structures of the lens space `L(p, q)` are labelled by the
integers modulo `p`, and the numbers are found by Euclid's algorithm.

## Main definitions

* `Published2.LensSpaceCorrection.lensCorrection p q i`: the number `d(-L(p, q), i)`.
* `Published2.LensSpaceCorrection.unknotCorrection p i`: the number `d(L(p, 1), i)`.
-/

namespace Published2.LensSpaceCorrection

/-- The **correction term** `d(-L(p, q), i)` of the lens space `L(p, q)` with the opposite
orientation, for coprime `p ≥ 1` and `q ≥ 1` and an integer `i` modulo `p`, by the recursion
`d(-L(p, q), i) = (p q - (2 i + 1 - p - q)²) / (4 p q) - d(-L(q, r), i)` with `0 ≤ i < p` and `r`
the remainder of `p` by `q`.

See more: kmos-monopoles-lens-space-surgeries p.67 ; ozsvath-szabo-absolutely-graded-floer p.26
Convention: `L(p, q)` is the result of `p / q` surgery on the unknot; the recursion ends at the 3-sphere `L(1, 0)`, whose number is zero. -/
def lensCorrection (p q : ℕ) (i : ℤ) : ℚ :=
  if 0 < q then
    (p * q - (2 * (i % p : ℤ) + 1 - p - q) ^ 2) / (4 * p * q) - lensCorrection q (p % q) (i % p)
  else 0
termination_by q
decreasing_by exact Nat.mod_lt p ‹_›

/-- The **correction term** `d(L(p, 1), i)` of the lens space `L(p, 1)`, the result of surgery on
the unknot with framing `p ≥ 1`: it is `((2 j - p)² - p) / (4 p)`, where `j` is the remainder of `i`
modulo `p`.

See more: ozsvath-szabo-absolutely-graded-floer p.33 -/
def unknotCorrection (p : ℕ) (i : ℤ) : ℚ :=
  ((2 * (i % p : ℤ) - p) ^ 2 - p) / (4 * p)

end Published2.LensSpaceCorrection
