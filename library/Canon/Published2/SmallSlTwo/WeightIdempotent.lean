/-
The weight idempotents of the small quantum group of `sl₂`.
-/
import Canon.QuantumGroup.SmallSlTwo.Algebra

/-!
# Weight idempotents

In the small quantum group `u_ζ(sl₂)` at a primitive `ℓ`-th root of unity the element `K` satisfies
`K ^ ℓ = 1`.  The discrete Fourier transform of its powers gives the projections onto its
eigenspaces.

## Main definitions

* `Published2.SmallSlTwo.weightIdempotent ζ ℓ j`: the idempotent `π_j`, on which `K` is `ζ ^ (-2j)`.
-/

noncomputable section

namespace Published2.SmallSlTwo

open QuantumGroup QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k]

/-- The **weight idempotent** `π_j = ℓ⁻¹ (ζ^(2j) K + ζ^(4j) K² + ⋯ + ζ^(2ℓj) K^ℓ)` of the small
quantum group `u_ζ(sl₂)`.

See more: cks-relation-between-wrt p.3
Convention: the index `j` is an integer, and `π_j` depends on `j` modulo `ℓ` only; where `ℓ` is zero in the field, which it is not if `ζ` is a primitive `ℓ`-th root of unity, the value is `0` by default. -/
def weightIdempotent (ζ : kˣ) (ℓ : ℕ) (j : ℤ) : SmallSlTwo ζ ℓ :=
  (ℓ : k)⁻¹ • ∑ i ∈ Finset.Icc 1 ℓ, (ζ : k) ^ (2 * i * j : ℤ) • K ζ ℓ ^ i

end Published2.SmallSlTwo
