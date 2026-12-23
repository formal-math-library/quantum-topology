import Mathlib.RingTheory.DedekindDomain.SInteger

/-!
# Non-degenerate solutions of the S-unit equation

The linear equation `a₁ x₁ + ⋯ + aₙ xₙ = 1` in unknowns that are `S`-units of a number field or, more
generally, of the field of fractions of a Dedekind domain. From a solution with a vanishing subsum
one gets others by scaling the terms of that subsum, and the finiteness theorems of Evertse and of
van der Poorten and Schlickewei concern the solutions without one.

## Main definitions

* `Published.UnitEquation.IsNondegenerateSolution`: solutions in `S`-units without vanishing subsum.
-/

namespace Published.UnitEquation

open IsDedekindDomain

/-- The family `x` is a **non-degenerate solution** of the `S`-**unit equation** `∑ aᵢ xᵢ = 1`: every
`xᵢ` is an `S`-unit of `K`, the sum is `1`, and no subsum over a non-empty set of indices is `0`.
Here `K` is the field of fractions of the Dedekind domain `R`, such as a number field with its ring
of integers, and `S` is a set of primes of `R`.

See more: Evertse–Schlickewei–Schmidt, Linear equations in variables which lie in a multiplicative group, Section 1
Convention: `S` lists the finite places only, the infinite ones always being allowed; it may be infinite, and the coefficients are any elements of `K`. -/
structure IsNondegenerateSolution {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) {ι : Type*}
    [Fintype ι] (a : ι → K) (x : ι → Kˣ) : Prop where
  /-- The unknowns are `S`-units. -/
  mem_unit : ∀ i, x i ∈ S.unit K
  /-- The equation. -/
  sum_eq_one : ∑ i, a i * x i = 1
  /-- No subsum vanishes. -/
  subsum_ne_zero : ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0

end Published.UnitEquation
