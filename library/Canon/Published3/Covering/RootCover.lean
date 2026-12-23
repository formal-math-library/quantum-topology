/-
The cyclic cover of a space branched along the zeros of a complex function.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs

/-!
# The root cover of a function

A continuous function `f : X → ℂ` has an `n`-th root on the space of the pairs of a point `x` and
an `n`-th root of `f x`.  This space is the `n`-fold cyclic cover of `X` branched along the zeros of
`f`: there are `n` points over a point where `f` does not vanish, permuted cyclically by the `n`-th
roots of unity, and one point over a zero.

## Main definitions

* `Published3.rootCover f n`: the space of the pairs.
* `Published3.rootCover.proj f n`: its projection to `X`.
-/

namespace Published3

variable {X : Type*}

/-- The **`n`-fold cyclic cover of `X` branched along the zeros** of a continuous function
`f : X → ℂ`, for `n ≥ 1`: the subspace of `X × ℂ` of the pairs `(x, w)` with `w ^ n = f x`.

See more: standard textbooks
Convention: the cover need not be connected; for `f = 1` it consists of `n` copies of `X`. The set is defined for every function and every `n`, but for `n = 0` it is not a cover. -/
def rootCover (f : X → ℂ) (n : ℕ) : Set (X × ℂ) :=
  {p | p.2 ^ n = f p.1}

/-- The **branched covering projection** `(x, w) ↦ x` of the `n`-fold cyclic cover branched along
the zeros of `f : X → ℂ`.

See more: standard textbooks -/
def rootCover.proj (f : X → ℂ) (n : ℕ) (p : rootCover f n) : X :=
  p.1.1

end Published3
