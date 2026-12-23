/-
Mapping classes which the quantum SU(2) representations send to elements of infinite order.
-/
import Canon.Export.Invariant.AMUProperty

/-!
# Mapping classes of infinite order in the quantum SU(2) representations

The quantum representation of the mapping class group of a surface depends on a root of unity and
on colours of the boundary circles and of the marked points.  A mapping class may have finite order
for some colours and infinite order for others.  The conjecture of Andersen, Masbaum and Ueno says
that a pseudo-Anosov class has, at every large enough level, infinite order for some colours.

## Main definitions

* `Published3.QuantumRep.HasInfiniteOrderColouring o P φ A Q`: the class `φ` has infinite order at
  the root `A` for some colours from the set `Q`.
* `Published3.QuantumRep.HasInfiniteOrderAtLargeLevels o P φ`: this holds at all large enough levels
  of the SU(2) theory.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The mapping class `φ` **has infinite order for some colours** from the set `Q`: the boundary
circles and the marked points have colours in `Q`, preserved by `φ`, for which the quantum
representation at `A` sends `φ` to an element of infinite order.

See more: bdky-growth-quantum-6j p.19
Convention: the source colours the boundary circles; marked points are coloured as well, and the class must preserve their colours; the order is that of the projective action, read off the operators by `QuantumRep.rep`. -/
def HasInfiniteOrderColouring (o : Manifold.Orientation I S) (P : Set S) (φ : Surface.Mod o P)
    (A : ℂˣ) (Q : Finset ℕ) : Prop :=
  Export.HasInfiniteOrderImage o P φ A Q

/-- The mapping class `φ` **has infinite order at all large levels** of the SU(2) theory: there is a
level from which on, at every level `r`, the class has infinite order for some colours among
`0, 1, …, r - 2`.

See more: bdky-growth-quantum-6j p.19
See more: detcherry-kalfagianni-gromov-norm p.4
Convention: the source's property is this one together with the one for SO(3); the theory at level `r` is taken at every primitive `4r`-th root of unity `A`, and the colours may depend on it. -/
def HasInfiniteOrderAtLargeLevels (o : Manifold.Orientation I S) (P : Set S)
    (φ : Surface.Mod o P) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
    HasInfiniteOrderColouring o P φ A (_root_.QuantumRep.colours r)

end Published3.QuantumRep

end
