import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement

/-!
# Infinite order at all large levels

A mapping class of a surface with marked points has infinite order in the quantum theory at a
parameter if some colouring of the marked points makes its image a projective operator of
infinite order. This file defines, for the SU(2) and for the SO(3) theory, the property of having
infinite order at all large levels, which is the sense in which a single mapping class is said to
satisfy the Andersen–Masbaum–Ueno conjecture.

## Main definitions

* `Canon.QuantumRep.HasInfiniteOrderAtLargeSUTwoLevels`: infinite order at all large levels of
  the SU(2) theory;
* `Canon.QuantumRep.HasInfiniteOrderAtLargeSOThreeLevels`: infinite order at all large odd
  levels of the SO(3) theory.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Finset M}

/-- Some colouring of the marked points by colours of the theory at `A` lying in `S` is preserved by
`φ` and gives it an image of infinite order: no positive power of `φ` acts as the identity on the
operator algebra of the coloured surface. Order is thus taken in the projective group, realised as
automorphisms of the operator algebra, and a colouring with zero state space never qualifies. -/
def HasInfiniteOrderColouring (A : ℂˣ) (S : Finset ℕ) (φ : MappingClassGroup o (P : Set M)) :
    Prop :=
  ∃ c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4)), (∀ p, (c p : ℕ) ∈ S) ∧
    ∃ h : φ ∈ colourPreservingSubgroup o (fun p => (c p : ℕ)),
      ¬ IsOfFinOrder (colouredQuantumRepresentation o ℂ A c ⟨φ, h⟩)

/-- The SU(2) quantum representations send the mapping class `φ` to elements of infinite order at
all large levels: for all large `r`, at every primitive `4r`-th root of unity, it has an image of
infinite order for some colouring by `0, …, r - 2`.


-/
def HasInfiniteOrderAtLargeSUTwoLevels (φ : MappingClassGroup o (P : Set M)) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
    HasInfiniteOrderColouring A (suTwoColours r) φ

/-- The SO(3) quantum representations send the mapping class `φ` to elements of infinite order at
all large levels: for all large odd `r`, at every primitive `2r`-th root of unity, it has an image
of infinite order for some colouring by the even numbers among `0, …, r - 2`.


-/
def HasInfiniteOrderAtLargeSOThreeLevels (φ : MappingClassGroup o (P : Set M)) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
    HasInfiniteOrderColouring A (soThreeColours r) φ

end Canon.QuantumRep

end
