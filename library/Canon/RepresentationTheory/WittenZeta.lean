/-
The sum of negative powers of the dimensions of the irreducible representations of a compact group.
-/
import Canon.RepresentationTheory.Lie.GKModule
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Witten's zeta function at natural numbers

For a compact group `G` the series `∑ (dim V) ^ (-m)` over the isomorphism classes `V` of
irreducible continuous finite-dimensional complex representations appears in Witten's formula for
the volume of the moduli space of flat connections.  Its value is taken in `[0, ∞]`.

## Main definition

* `Representation.wittenZeta G m`: the sum of the series.
-/

open scoped ENNReal

namespace Representation

universe u

/-- Witten's zeta function of the compact group `G` at the natural number `m`: the sum of
`(dim V) ^ (-m)` over the isomorphism classes `V` of irreducible continuous finite-dimensional
complex representations of `G`, an element of `[0, ∞]`, infinite where the series diverges.  The
classes are those of `UnitaryDual G`, and any member of a class gives its dimension.

See more: standard textbooks -/
noncomputable def wittenZeta (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    (m : ℕ) : ℝ≥0∞ :=
  ∑' V : UnitaryDual G,
    ((Quotient.out (s := ContinuousIrrep.setoid G) V).n : ℝ≥0∞)⁻¹ ^ m

end Representation
