import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Weyl quantum ordering

For elements `Y 0, …, Y (k - 1)` of an algebra that commute up to powers of a unit `ω`, say
`Y i * Y j = ω ^ (2 * a i j) • (Y j * Y i)`, the product `Y 0 * ⋯ * Y (k - 1)` depends on the
order of its factors. Multiplying it by `ω ^ (-∑ i < j, a i j)` gives an element that does not:
the Weyl quantum ordering of the monomial.

## Main definitions

* `Skein.weylOrdering ω a Y`: the Weyl quantum ordering of the monomial `Y 0 * ⋯ * Y (k - 1)`.

Its invariance under permutations of the factors is proved in `Canon.Lemmas.Skein.WeylOrdering`.
-/

namespace Skein

/-- The *Weyl quantum ordering* `[Y 0 ⋯ Y (k - 1)]` of a monomial in elements `Y i` of an algebra
with commutation exponents `a i j`, for a unit `ω` of the ground ring: the ordered product
`Y 0 * Y 1 * ⋯ * Y (k - 1)` multiplied by `ω ^ (-∑ i < j, a i j)`.

It is meant for elements with `Y i * Y j = ω ^ (2 * a i j) • (Y j * Y i)` and `a j i = -a i j`,
and then it does not depend on the order of the factors.

See more: bonahon-wong-quantum-traces p.15; bonahon-wong-representations-II p.4
Convention: the integers `a i j` are part of the data, and the formula is taken as it stands for all `Y` and `a`, also when the commutation relations fail. -/
def weylOrdering {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (ω : Rˣ) {k : ℕ}
    (a : Fin k → Fin k → ℤ) (Y : Fin k → A) : A :=
  ((ω ^ (-∑ i, ∑ j ∈ Finset.Ioi i, a i j) : Rˣ) : R) • (List.ofFn Y).prod

end Skein
