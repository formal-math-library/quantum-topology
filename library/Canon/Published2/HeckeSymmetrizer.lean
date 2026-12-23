import Canon.Published2.HeckeA.StandardBasis

/-!
# The symmetrizers of the Hecke algebra of type A

The Young symmetrizers of a row and of a column are the average over the symmetric group and the
average with signs. In the Hecke algebra on `n` strands they become sums over the permutation
braids, whose weights are powers of a scalar: the idempotents that belong to the two one-dimensional
representations.

## Main definitions

* `Published2.heckeSymmetrizer a b c n`: the idempotent of the weight `c`.
-/

namespace Published2

variable {R : Type*} [CommRing R]

/-- The *symmetrizer* of the Hecke algebra on `n` strands with the quadratic relation
`T ^ 2 = a T + b`, for a scalar `c` with `b c ^ 2 = a c + 1`: the sum `∑ c ^ ℓ(π) T_π` over the
permutations, divided by `∑ (b c ^ 2) ^ ℓ(π)` to make it idempotent, where `ℓ(π)` is the number of
inversions of `π`. The generators act on it by the scalar `b c`.

For the skein relation `x⁻¹ σ - x σ⁻¹ = s - s⁻¹`, that is `a = x (s - s⁻¹)` and `b = x ^ 2`, the
weight `c = x⁻¹ s` gives the idempotent of a row, and `c = -x⁻¹ s⁻¹` that of a column.

See more: blanchet-hecke-algebras-modular p.5
See more: aiston-morton-idempotents-hecke p.11
Convention: where the sum of the powers of `b c ^ 2`, a power of `s` times the quantum factorial `[n]!` in the source, has no inverse, the element is `0`. -/
noncomputable def heckeSymmetrizer (a b c : R) (n : ℕ) : HeckeAlgebraB R a b n :=
  Ring.inverse (∑ π : Equiv.Perm (Fin n), (b * c ^ 2) ^ Garside.Perm.invCount π) •
    ∑ π, c ^ Garside.Perm.invCount π • HeckeA.standardBasis a b n π

end Published2
