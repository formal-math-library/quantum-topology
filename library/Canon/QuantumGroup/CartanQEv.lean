import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The elements `Q^ev(n)` of the Cartan part

Habiro and Lê give the Cartan part of their integral forms of a quantized enveloping algebra a
basis of elements `Q^ev(n)`, indexed by tuples `n` of natural numbers, one for each simple root.
These elements live in the algebra of Laurent polynomials in the Cartan generators `K_j` over the
field of rational functions in `v`; the quantum group itself is not needed to write them down.

The Laurent polynomial algebra is the group algebra of the free abelian group `ι → ℤ` over
`RatFunc k`: the basis element of a vector `μ` is the monomial `∏ K_j ^ μ j`, and `K_j` is the
basis element of the `j`-th unit vector.

## Main definition

* `HabiroLe.cartanQEv k d n`: the element `Q^ev(n)`, for the exponents `d j` with `q_j = q ^ d j`
  and `q = v ^ 2`.
-/

namespace HabiroLe

open AddMonoidAlgebra

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element `Q^ev(n)` of the Laurent polynomial algebra in the Cartan generators `K_j`,
`j ∈ ι`, over the field of rational functions in `v`.  The algebra is the group algebra over
`RatFunc k` of the group `ι → ℤ`, in which `K_j` is the basis element of the `j`-th unit vector
and `v` is `RatFunc.X`.  With `q_j = v ^ (2 * d j)`, that is `q_j = q ^ d j` for `q = v ^ 2`,

`Q^ev(n) = ∏ j, K_j ^ (-2 ⌊n j / 2⌋) * (q_j ^ (-⌊(n j - 1) / 2⌋) * K_j ^ 2; q_j)_(n j) /
(q_j; q_j)_(n j)`,

where `(x; q)_m` is the product of the `m` factors `1 - x * q ^ i`, `i = 0, …, m - 1`, and `⌊ ⌋`
is the floor of a rational number, so that `⌊-1/2⌋ = -1`.

The source has `k = ℚ`, the index set of the simple roots of a simple Lie algebra, and for `d j`
the half square length of the `j`-th simple root, which is `1`, `2` or `3`; here `k` is any field
and `d` any family of natural numbers.

See more: habiro-le-unified-simple-lie p.56
See more: habiro-le-unified-simple-lie p.56
Convention: if `d j = 0` and `n j ≥ 1` then `(q_j; q_j)_(n j) = 0` and its inverse is read as `0`, so `Q^ev(n) = 0`; the source has `d j ≥ 1`, where no denominator vanishes. -/
noncomputable def cartanQEv (d n : ι → ℕ) : AddMonoidAlgebra (RatFunc k) (ι → ℤ) :=
  ∏ j,
    single (Pi.single j (-(2 * ⌊(n j : ℚ) / 2⌋))) (1 : RatFunc k) *
      (∏ i ∈ Finset.range (n j),
        (1 - single (Pi.single j 2)
          ((RatFunc.X ^ (2 * d j)) ^ (-⌊((n j : ℚ) - 1) / 2⌋) * (RatFunc.X ^ (2 * d j)) ^ i))) *
      single 0
        (∏ i ∈ Finset.range (n j), (1 - RatFunc.X ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i))⁻¹

end HabiroLe
