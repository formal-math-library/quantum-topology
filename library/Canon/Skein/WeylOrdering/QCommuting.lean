import Canon.Skein.WeylOrdering

/-!
# The Weyl quantum ordering of elements that commute up to powers of a unit

Elements `Y 0, …, Y (k - 1)` of an algebra which commute with each other up to even powers of a
unit `ω` of the ground ring, the exponents being recorded as an antisymmetric array of integers,
have a Weyl quantum ordering: their product in the given order, rescaled by a power of `ω` so
that the result no longer depends on that order.

## Main definitions

* `Skein.IsQCommuting ω a Y`: the elements `Y i` commute up to the powers `ω ^ (2 * a i j)`,
  and the integers `a i j` are antisymmetric.
* `Skein.weylQuantumOrdering ω a Y h`: the Weyl quantum ordering of such elements, which is
  `Skein.weylOrdering ω a Y`.
-/

namespace Skein

/-- The elements `Y 0, …, Y (k - 1)` of an algebra over a commutative semiring `R` commute with
each other up to powers of the unit `ω` of `R`, with the exponents `a i j`: the integers `a i j`
satisfy `a j i = -a i j`, and `Y i * Y j = ω ^ (2 * a i j) • (Y j * Y i)` for all `i` and `j`. -/
def IsQCommuting {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (ω : Rˣ) {k : ℕ}
    (a : Fin k → Fin k → ℤ) (Y : Fin k → A) : Prop :=
  (∀ i j, a j i = -a i j) ∧
    ∀ i j, Y i * Y j = ((ω ^ (2 * a i j) : Rˣ) : R) • (Y j * Y i)

/-- The *Weyl quantum ordering* `[Y 0 Y 1 ⋯ Y (k - 1)]` of elements `Y i` of an algebra that
commute up to powers of a unit `ω`, with antisymmetric integer exponents `a i j`, so that
`Y i * Y j = ω ^ (2 * a i j) • (Y j * Y i)`: the product `Y 0 * Y 1 * ⋯ * Y (k - 1)` in this
order, multiplied by the scalar `ω ^ (-∑ i < j, a i j)`. It is `Skein.weylOrdering` applied to
the exponents and the elements.

See more: bonahon-wong-quantum-traces p.15
Convention: no element at all (`k = 0`) is admitted too, and then the Weyl quantum ordering is `1`. -/
def weylQuantumOrdering {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (ω : Rˣ)
    {k : ℕ} (a : Fin k → Fin k → ℤ) (Y : Fin k → A) (_h : IsQCommuting ω a Y) : A :=
  weylOrdering ω a Y

end Skein
