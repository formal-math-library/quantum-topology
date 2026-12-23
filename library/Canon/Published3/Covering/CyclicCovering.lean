/-
Cyclic coverings of a given order.
-/
import Canon.Topology.Covering.Deck
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Connected.PathConnected

/-!
# Cyclic coverings

An `n`-fold cyclic covering is a connected regular covering whose group of covering transformations
is cyclic of order `n`.

## Main definition

* `Published3.IsCyclicCovering p n`: the map `p` is an `n`-fold cyclic covering.
-/

namespace Published3

/-- The map `p : E → X` is an **`n`-fold cyclic covering** of `X`: a covering map onto `X` with
connected total space, whose covering transformations form a cyclic group of order `n` and carry
every point of a fibre to every other point of it.

See more: ni-wu-cosmetic-surgeries-knots p.8
Convention: the total space is path-connected; `n = 0` stands for the infinite cyclic coverings, so that `n` is the number of sheets, read as `0` when it is infinite. -/
structure IsCyclicCovering {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X)
    (n : ℕ) : Prop extends IsNormalCovering p where
  /-- The map is onto. -/
  surjective : Function.Surjective p
  /-- The total space is connected. -/
  pathConnectedSpace : PathConnectedSpace E
  /-- The group of covering transformations is cyclic. -/
  isCyclic : IsCyclic (deckTransformations p)
  /-- The group of covering transformations has order `n`. -/
  natCard : Nat.card (deckTransformations p) = n

end Published3
