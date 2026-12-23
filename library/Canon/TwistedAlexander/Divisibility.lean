import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Order.Lattice.Nat

/-!
# Divisibility of an integer-valued homomorphism

A homomorphism `ψ : H → ℤ`, written here as a monoid homomorphism into `Multiplicative ℤ`, is
divisible by a natural number `n` if `ψ = n ψ'` for some homomorphism `ψ' : H → ℤ`. The
divisibility of `ψ` is the largest such `n`. For a cohomology class `φ ∈ H¹(N; ℤ) = Hom(π₁(N), ℤ)`
and a finite-index subgroup of `π₁(N)` it measures how far the restricted class is from being
primitive.

## Main definitions

* `MonoidHom.divisibility ψ`: the largest `n` with `ψ = ψ' ^ n` for some `ψ'`.
-/

namespace MonoidHom

variable {H : Type*} [Group H]

open Classical in
/-- The *divisibility* of a homomorphism `ψ : H → ℤ`: the largest natural number `n` such that
`ψ = n ψ'` for some homomorphism `ψ' : H → ℤ`. Homomorphisms to `ℤ` are written multiplicatively,
as maps into `Multiplicative ℤ`, so the condition reads `ψ = ψ' ^ n`. For a non-trivial `ψ` the
numbers `n` with this property are bounded, and the divisibility is the non-negative generator of
the subgroup `ψ(H)` of `ℤ`.

See more: friedl-vidussi-twisted-alexander-fibered p.2
Convention: the trivial homomorphism, for which every `n` qualifies and no largest one exists, gets divisibility `0`. -/
noncomputable def divisibility (ψ : H →* Multiplicative ℤ) : ℕ :=
  if ψ = 1 then 0 else sSup {n : ℕ | ∃ ψ' : H →* Multiplicative ℤ, ψ = ψ' ^ n}

end MonoidHom
