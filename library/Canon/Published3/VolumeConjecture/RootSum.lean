/-
Sums of quotients of q-factorials at a root of unity.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sums at a root of unity

The formulas which Kashaev found for his invariants of the knots `4₁`, `5₂` and `6₁`, and which are
known for the other knots with few crossings, have one shape: a sum over several indices of
quotients of the factorials `(q)_n = (1 - q) ⋯ (1 - q ^ n)` and of their conjugates, at a root of
unity `q`, times a power of `q` whose exponent is a quadratic polynomial of the indices.

## Main definitions

* `Published3.RootSum`: the data of such a sum.
* `Published3.RootSum.value`: its value at a root of unity.
-/

open Matrix

namespace Published3

/-- The **data of a sum at a root of unity** over the integers `r i`, `i ∈ ι`, whose terms are
proper `q`-hypergeometric: a power of `q` with a quadratic polynomial of the indices as exponent,
times one factor for each `j ∈ J`.  The factor is a power of the factorial `(q)_n`, or of its
conjugate `(q⁻¹)_n`, at a linear form `n` of the indices.

See more: garoufalidis-le-q-holonomic p.9
See more: bettin-drappeau-modularity-value-distribution p.21
See more: kashaev-hyperbolic-volume-conjecture p.3
Convention: Bettin and Drappeau have exponents `1` and `-1`, factorials divided by `√N` and no power of `q`; Kashaev's formulas have a power of `q`; in the general form the factorials are `(A; q)_n` for any `A`, here `q` or its conjugate, and linear forms may have constants. -/
structure RootSum (ι J : Type*) where
  /-- The coefficients of the linear form of the factor `j`. -/
  form : J → ι → ℤ
  /-- The sign of the factor `j`: `1` for the factorial of `q`, `-1` for its conjugate. -/
  sign : J → ℤˣ
  /-- The exponent of the factor `j`. -/
  exponent : J → ℤ
  /-- The quadratic part of the exponent of `q`. -/
  quadratic : Matrix ι ι ℤ
  /-- The linear part of the exponent of `q`. -/
  linear : ι → ℤ
  /-- The exponent of `N` in front of the sum. -/
  level : ℤ

namespace RootSum

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Field K]

/-- The summand of a sum at a root of unity for the indices `r`. -/
def term (D : RootSum ι J) (q : K) (r : ι → ℤ) : K :=
  q ^ (r ⬝ᵥ D.quadratic *ᵥ r + D.linear ⬝ᵥ r) *
    ∏ j, qPochhammerSelf (q ^ (D.sign j : ℤ)) (D.form j ⬝ᵥ r).toNat ^ D.exponent j

/-- The **value at the `N`-th root of unity** `q` of the sum with the data `D`: the sum of its terms
over the indices `0 ≤ r i < N` at which all linear forms take values from `0` to `N - 1`, those
of the factors with exponent `0` included, times a power of `N`.

See more: bettin-drappeau-modularity-value-distribution p.21
Convention: `q` is any primitive root of unity in any field; its conjugate is `q⁻¹`.  A condition such as `k ≤ l` is given by the linear form `l - k` with exponent `0`. -/
def value (D : RootSum ι J) (N : ℕ) (q : K) : K :=
  (N : K) ^ D.level * ∑ r ∈ Fintype.piFinset fun _ => Finset.Ico 0 (N : ℤ) with
    ∀ j, D.form j ⬝ᵥ r ∈ Finset.Ico 0 (N : ℤ), D.term q r

end RootSum

end Published3
