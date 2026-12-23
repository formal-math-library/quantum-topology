import Canon.Algebra.BigOperators.QPochhammer
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The weight of a crossing in the state sum of the coloured Jones polynomial

Garoufalidis and Lê compute the coloured Jones polynomial of a link whose components all carry the
`(n + 1)`-dimensional module of quantum `sl(2)` from a diagram in which both strands of every
crossing are directed downwards.  A state labels the arcs between the crossings by numbers from
`0` to `n`, and the polynomial is the sum over the states of a product of local weights.  This
file gives the weight of a crossing.

## Main definitions

* `Published3.ColouredJones.crossingWeight v n s a b c d`: the weight of a crossing of sign `s`
  with the labels `a`, `b` below and `c`, `d` above, where `v` is a square root of `q`.
-/

namespace Published3.ColouredJones

variable {R : Type*} [CommRing R]

/-- The weight of a crossing in the state sum for the coloured Jones polynomial of colour `n`, the
`(n + 1)`-dimensional module.  Both strands are directed downwards; `a` and `b` are the labels of
the lower left and the lower right arc, `c` and `d` those of the upper left and the upper right
arc, and `q = v²`.  The weight is not zero only for labels from `0` to `n` with `a + b = c + d`,
where `a - d = c - b`.  At a positive crossing this difference must be `k ≥ 0`, and the weight is
`v^(n + n d + n b - a b - d c) (q)_k [n - d choose k] [c choose k]`.  At a negative crossing it
must be `-k ≤ 0`, and the weight is
`(-1)^k v^(-n - n b - n d + b d + a c - k) (q)_k [n - c choose k] [d choose k]`.  Here
`(q)_k = (1 - q) ⋯ (1 - q^k)`, and the brackets are Gaussian binomial coefficients in `q`.

See more: garoufalidis-le-nahm-sums p.13
See more: garoufalidis-le-nahm-sums p.12
See more: garoufalidis-le-nahm-sums p.17
Convention: `v` is any unit of any commutative ring, for the source `q^(1/2)`; `s` is `true` for a positive crossing; labels that are not those of an `n`-admissible state have the weight 0. -/
def crossingWeight (v : Rˣ) (n : ℕ) (s : Bool) (a b c d : ℕ) : R :=
  if (a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n) ∧ a + b = c + d ∧ if s then d ≤ a else a ≤ d then
    if s then
      (v ^ (n + n * d + n * b - a * b - d * c : ℤ) : Rˣ) * qPochhammerSelf (v ^ 2 : R) (c - b) *
        qBinomial (v ^ 2) (n - d) (a - d) * qBinomial (v ^ 2) c (c - b)
    else
      (-1) ^ (b - c) * (v ^ (-n - n * b - n * d + b * d + a * c - b + c : ℤ) : Rˣ) *
        qPochhammerSelf (v ^ 2 : R) (b - c) * qBinomial (v ^ 2) (n - c) (b - c) *
        qBinomial (v ^ 2) d (d - a)
  else 0

end Published3.ColouredJones
