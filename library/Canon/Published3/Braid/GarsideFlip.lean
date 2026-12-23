import Canon.Braid.Positive

/-!
# The symmetry of the braid group given by the half twist

Conjugation by the Garside element `Δ` turns a braid around the vertical line through its middle:
it numbers the strands from the other side and exchanges the generators `σ i` and `σ (n - 2 - i)`.

## Main definitions

* `Published3.garsideFlip n`: the automorphism `τ` of the braid group on `n` strands,
  `τ X = Δ⁻¹ * X * Δ`.
-/

namespace Published3

/-- The symmetry `τ` of the braid group on `n` strands given by a half twist of all strands: the
inner automorphism `X ↦ Δ⁻¹ * X * Δ`, for the Garside element `Δ = Braid.garside n`. It sends the
generator `σ i` to `σ (n - 2 - i)`, so that a word for `τ X` is obtained from a word for `X` by
counting the generators from the other end, each with the exponent it had.

See more: birman-brendle-braids-survey p.62
Convention: the generators are numbered from 0, so that `σ i` and `σ (n - 2 - i)` are the generators σ_{i+1} and σ_{n-(i+1)} of the source. -/
def garsideFlip (n : ℕ) : MulAut (Braid.BraidGroup n) :=
  MulAut.conj (Braid.garside n)⁻¹

end Published3
