/-
The algebraic equations of the stationary points of a sum at a root of unity.
-/
import Canon.Published3.VolumeConjecture.RootSum

/-!
# Stationary points of sums at a root of unity

For large `N` the factorial `(q)_n` at `q = exp (2πi / N)` is the exponential of a multiple of `N`
by a dilogarithm of `z = q ^ n`, and a sum at a root of unity is approximated by an integral over
the numbers `z i = q ^ r i`.  The stationary points of its integrand are the solutions of algebraic
equations.

## Main definitions

* `Published3.RootSum.IsStationary`: the numbers `z i` solve these equations.
-/

namespace Published3.RootSum

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Field K]

/-- The nonzero numbers `z i` are a **stationary point** of the sum with the data `D`: they solve
for every index `i` the algebraic equation
`∏ k, z k ^ (A i k + A k i) * ∏ j, (1 - z ^ (s j * κ j)) ^ (e j * κ j i) = 1`, where `A` is the
quadratic part of the exponent of `q`, and `κ j`, `s j`, `e j` are the linear form, the sign and
the exponent of the factor `j`.

See more: kashaev-hyperbolic-volume-conjecture p.6
Convention: the equation of the index `i` says that the quotient of the summands at two neighbouring indices tends to `1`. -/
def IsStationary (D : RootSum ι J) (z : ι → K) : Prop :=
  (∀ i, z i ≠ 0) ∧ ∀ i, (∏ k, z k ^ (D.quadratic i k + D.quadratic k i)) *
    ∏ j, (1 - ∏ k, z k ^ (D.sign j * D.form j k)) ^ (D.exponent j * D.form j i) = 1

end Published3.RootSum
