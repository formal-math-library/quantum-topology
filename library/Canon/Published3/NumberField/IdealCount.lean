import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The number of ideals of given norm

The Dedekind zeta function of a number field `K` is the sum of `N(I) ^ (-s)` over the nonzero ideals
`I` of the ring of integers of `K`.  Collecting the ideals of the same norm turns it into a
Dirichlet series, and its coefficient at `n` is the number of ideals of norm `n`.

## Main definition

* `Published3.idealCount K n`: the number of ideals of norm `n` in the ring of integers of `K`.
-/

open scoped NumberField

namespace Published3

/-- The number of ideals of norm `n` in the ring of integers of the number field `K`, where the
norm of an ideal is its index.  For `n ≥ 1` it is finite, and it is the coefficient of `n ^ (-s)` in
the Dedekind zeta function of `K`.

See more: lenstra-algorithms-ant-bams p.30
Convention: the zero ideal has norm `0`, so the number is `1` for `n = 0`, a value that the zeta function does not use. -/
noncomputable def idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

end Published3
