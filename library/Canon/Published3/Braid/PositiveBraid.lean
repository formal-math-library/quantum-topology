import Canon.Lemmas.Braid.Positive

/-!
# Length and runs in the positive braid monoid

Artin's relations keep the number of letters of a positive word, which gives the length of a
positive braid. Garside's half twist is a product of runs `σ_1 σ_2 ⋯ σ_k`. The words that complete
two generators to their least common right multiple are given by the complement
`Published3.artinComplement` of the Coxeter matrix of type `A`.

## Main definitions

* `Published3.PositiveBraid.length n`: the length, as a homomorphism to the natural numbers.
* `Published3.PositiveBraid.ascendingRun k`: the product of the first `k` generators.
-/

namespace Published3.PositiveBraid

open Braid

/-- The **length** of positive braids on `n` strands: the homomorphism from the positive braid
monoid to the natural numbers with addition, written multiplicatively, that sends every generator
to `1`. A positive braid is sent to the number of letters of any positive word that represents it.

See more: birman-brendle-braids-survey p.61 -/
def length (n : ℕ) : PositiveBraidMonoid n →* Multiplicative ℕ :=
  PositiveBraidMonoid.length n

variable {n : ℕ}

/-- The **ascending run** of the first `k` generators: the positive braid
`σ 0 * σ 1 * ⋯ * σ (k - 1)` on `n` strands, where `k < n`. Garside's half twist is the product of
the ascending runs, from the longest to the shortest.

See more: standard textbooks
Convention: the generators are numbered from 0, so that this is the word σ_1 σ_2 ⋯ σ_k of the literature. -/
def ascendingRun (k : Fin n) : PositiveBraidMonoid n :=
  (((List.finRange (n - 1)).take k).map PositiveBraidMonoid.σ).prod

end Published3.PositiveBraid
