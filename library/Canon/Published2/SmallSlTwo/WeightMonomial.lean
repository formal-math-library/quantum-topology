/-
The weight monomials of the small quantum group of `sl₂`.
-/
import Canon.Published2.SmallSlTwo.WeightIdempotent

/-!
# Weight monomials

The monomials `F ^ a K ^ b E ^ c` form a basis of the small quantum group `u_ζ(sl₂)`. Replacing the
powers of `K` by their discrete Fourier transforms, the weight idempotents, gives another basis,
made of weight vectors on both sides.

## Main definitions

* `Published2.SmallSlTwo.weightMonomial ζ ℓ a j c`: the product `F ^ a π_j E ^ c`.
-/

noncomputable section

namespace Published2.SmallSlTwo

open QuantumGroup QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k]

/-- The **weight monomial** `F ^ a π_j E ^ c` of the small quantum group `u_ζ(sl₂)`, where `π_j` is
the weight idempotent.

See more: standard notion (Kerler, Mapping class group actions on quantum doubles)
Convention: those with `a`, `j` and `c` from `0` to `ℓ - 1` form a basis. -/
def weightMonomial (ζ : kˣ) (ℓ a : ℕ) (j : ℤ) (c : ℕ) : SmallSlTwo ζ ℓ :=
  F ζ ℓ ^ a * weightIdempotent ζ ℓ j * E ζ ℓ ^ c

end Published2.SmallSlTwo
