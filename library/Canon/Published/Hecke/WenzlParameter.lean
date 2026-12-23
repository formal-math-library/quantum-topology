/-
The parameters of Wenzl's Markov traces on the tower of Hecke algebras.
-/
import Canon.Published.Hecke.QuantumInteger

/-!
# The parameters of Wenzl's Markov traces

A Markov trace `tr` on the tower of the Hecke algebras of type `A` with the quadratic relation
`(g - q) (g + 1) = 0` is determined by its value `z = tr g` on a generator, or by its value
`η = tr e` on the idempotent `e = (q - g) / (1 + q)` of a generator.  For every positive integer `N`
there is one that comes from the quantum group of `𝔰𝔩_N`: it factors through the quotient whose
representations belong to Young diagrams with at most `N` rows.  When `q` is the root of unity
`exp (2 π i / (N + K))`, this trace is positive; these are the traces of Wenzl's subfactors.

## Main definitions

* `Published.Hecke.wenzlWeight`: the value `η` of this trace on the idempotent of a generator.
* `Published.Hecke.wenzlParameter`: its value `z` on a generator.
-/

namespace Published.Hecke

variable {F : Type*} [Field F]

/-- The value `η = (q - q ^ N) / ((1 + q) (1 - q ^ N))` of Wenzl's Markov trace for the integer `N`
on the idempotent `e = (q - g) / (1 + q)` of a generator `g` of the Hecke algebra with the quadratic
relation `(g - q) (g + 1) = 0`.

See more: andersen-ueno-rt-from-cft p.15
Convention: `q` is `exp (2 π i / (N + K))` in the source, where `K` is the level; here it is any element of a field with `q ≠ -1` and `q ^ N ≠ 1`, and the value is `0` for other `q`. -/
def wenzlWeight (q : F) (N : ℕ) : F :=
  (q - q ^ N) / ((1 + q) * (1 - q ^ N))

/-- The value `z = q ^ N / [N]_q = q ^ N (q - 1) / (q ^ N - 1)` of Wenzl's Markov trace for the
integer `N` on a generator `g` of the Hecke algebra with the quadratic relation
`(g - q) (g + 1) = 0`.

See more: jordans-sl-n-type p.18
Convention: `[N]_q` is the sum `1 + q + ⋯ + q ^ (N - 1)`; the value is `0` when this sum vanishes. -/
noncomputable def wenzlParameter (q : F) (N : ℕ) : F :=
  q ^ N / quantumInteger q N

end Published.Hecke
