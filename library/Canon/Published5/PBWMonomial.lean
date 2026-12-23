import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Defs

/-!
# Poincaré–Birkhoff–Witt monomials

## Main definition

* `Published5.pbwMonomial R x k`: the ordered product of the powers `x i ^ k i` in the universal
  enveloping algebra of a Lie algebra.
-/

universe u v w

namespace Published5

/-- The **Poincaré–Birkhoff–Witt monomial** `x₁^{k₁} ⋯ xₙ^{kₙ}` in the universal enveloping algebra
of the Lie algebra `L`: the product of the powers, with the exponents `k`, of the elements `x i` of
`L`, in the order of the indices.

See more: kirillov-jr-lie-groups-lie-algebras p.54
Convention: the source takes an ordered basis of a Lie algebra of finite dimension over a field; here the scalars form a commutative ring and the elements any family with a linearly ordered index set, and finitely many exponents are not zero. -/
noncomputable def pbwMonomial (R : Type u) {L : Type v} {ι : Type w} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (x : ι → L) (k : ι →₀ ℕ) : UniversalEnvelopingAlgebra R L :=
  (k.support.sort.map fun i => UniversalEnvelopingAlgebra.ι R (x i) ^ k i).prod

end Published5
