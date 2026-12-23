/-
The normalised trace of the Jones–Wenzl projections.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The trace of the Jones–Wenzl projections

The trace of the Jones–Wenzl projection on `n` strands is a quotient of a Chebyshev polynomial in
the loop value `δ` and a power of `δ`.  Its sign decides for which indices there are subfactors.

## Main definition

* `Published2.TemperleyLieb.jonesWenzlTrace δ n`: the normalised trace of the Jones–Wenzl
  projection.
-/

namespace Published2.TemperleyLieb

/-- The **normalised trace of the Jones–Wenzl projection** on `n` strands at the loop value `δ`, the
trace of the unit being `1`: the number `S n (δ) / δ ^ n`, where `S 0 = 1`, `S 1 = X` and
`S (n + 2) = X * S (n + 1) - S n` are the Chebyshev polynomials of the second kind.  With
`δ = q + q⁻¹` it is the quantum integer `[n + 1]` divided by `[2] ^ n`.

See more: standard textbooks
Convention: the loop value is the square root `δ ≠ 0` of the index; at `δ = 0` the formula gives `0` for `n > 0`. -/
noncomputable def jonesWenzlTrace {K : Type*} [Field K] (δ : K) (n : ℕ) : K :=
  (Polynomial.Chebyshev.S K n).eval δ / δ ^ n

end Published2.TemperleyLieb
