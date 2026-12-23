/-
Weyl's relations for clock and shift operators.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Clock and shift operators

A representation of a finite Heisenberg group is given by pairs of operators of order `m`, a shift
and a clock for each degree of freedom, that commute up to a root of unity.

## Main definition

* `Published3.IsClockShiftSystem ζ m X Z`: the operators `X i` and `Z i` satisfy Weyl's relations.
-/

namespace Published3

/-- The operators `X i` and `Z i` on the vector space `V` are the *shifts* and *clocks* of a system
of degrees of freedom `i` with `m` levels each: they satisfy Weyl's relations for the primitive root
of unity `ζ` of order `m`. All have order dividing `m`; shifts commute with shifts and clocks with
clocks; operators of different degrees of freedom commute, and `Z i X i = ζ X i Z i`. In other words
`V` is a representation of the finite Heisenberg group in which its centre acts through `ζ`.

See more: larsen-wang-density-so-3 p.10
See more: cui-wang-universal-quantum-computation p.3
Original citation: Weyl, The Theory of Groups and Quantum Mechanics.
See more: Gottesman, Fault-tolerant quantum computation with higher-dimensional systems,
arXiv:quant-ph/9802007, Section 2, equation (4)
Convention: any number of degrees of freedom, where the sources have one; a shift takes the level `a` to `a + 1` and a clock multiplies it by `ζ ^ a`, as for the gates `X`, `Z` of Cui and Wang; the representation need not be irreducible. -/
structure IsClockShiftSystem {k ι V : Type*} [Field k] [AddCommGroup V] [Module k V] (ζ : k) (m : ℕ)
    [NeZero m] (X Z : ι → Module.End k V) : Prop where
  /-- The scalar is a primitive root of unity of order `m`. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ m
  /-- A shift has order dividing `m`. -/
  shift_pow : ∀ i, X i ^ m = 1
  /-- A clock has order dividing `m`. -/
  clock_pow : ∀ i, Z i ^ m = 1
  /-- Shifts commute. -/
  shift_comm : ∀ i j, Commute (X i) (X j)
  /-- Clocks commute. -/
  clock_comm : ∀ i j, Commute (Z i) (Z j)
  /-- The clock and the shift of one degree of freedom commute up to the root of unity. -/
  clock_mul_shift : ∀ i, Z i * X i = ζ • (X i * Z i)
  /-- The clock and the shift of different degrees of freedom commute. -/
  clock_shift_comm : ∀ i j, i ≠ j → Commute (Z i) (X j)

end Published3
