/-
Spaces with finite total homotopy and their homotopy cardinality.
-/
import Canon.Topology.Homotopy.FiniteGroupoid
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Homotopy cardinality

A space has finite total homotopy, or is π-finite, when it is a finite `n`-groupoid for some `n`:
it has finitely many path components, all homotopy groups are finite, and those of high degree
vanish.  Such a space is counted by adding, over its path components, the alternating product of
the orders of the homotopy groups.

## Main definitions

* `Topology.HasFiniteTotalHomotopy X`: the space `X` is π-finite.
* `Topology.homotopyWeight X x`: the alternating product at the base point `x`.
* `Topology.homotopyCardinality X`: the sum of the weights over the path components.
-/

namespace Topology

/-- A topological space has **finite total homotopy** (it is **π-finite**) when it has finitely
many path components, its homotopy groups of positive degree are finite at every base point, and
they are trivial above some degree which serves for all base points.

See more: lurie-ec3 p.21
See more: teleman-five-lectures-tft p.4 -/
def HasFiniteTotalHomotopy (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ n, IsFiniteGroupoid n X

/-- The **homotopy weight** of a space at a base point `x`: the alternating product
`|π₁(X, x)|⁻¹ · |π₂(X, x)| · |π₃(X, x)|⁻¹ ⋯` of the orders of the homotopy groups at `x`.

See more: teleman-five-lectures-tft p.4
See more: fhlt-tqft-compact-lie-groups p.30
Convention: the degrees are `i + 1` for natural numbers `i`; outside the spaces with finite total homotopy the value is a default, an infinite group having order `0` and a product with infinitely many factors different from `1` being `1`. -/
noncomputable def homotopyWeight (X : Type*) [TopologicalSpace X] (x : X) : ℚ :=
  ∏ᶠ i : ℕ, (Nat.card (π_ (i + 1) X x) : ℚ) ^ ((-1 : ℤ) ^ (i + 1))

/-- The **homotopy cardinality** of a space: the sum, over its path components, of the homotopy
weight at a point of the component.

See more: teleman-five-lectures-tft p.4
See more: fhlt-tqft-compact-lie-groups p.30
Convention: the point of a component is chosen, the weight not depending on it; outside the spaces with finite total homotopy the value is a default, that of `homotopyWeight` summed over the components, and `0` if infinitely many of them have non-zero weight. -/
noncomputable def homotopyCardinality (X : Type*) [TopologicalSpace X] : ℚ :=
  ∑ᶠ c : ZerothHomotopy X, homotopyWeight X c.out

end Topology
