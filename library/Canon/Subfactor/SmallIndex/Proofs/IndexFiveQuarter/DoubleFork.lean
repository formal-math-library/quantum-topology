import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.DoubleForkDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled

/-!
# Index up to `21 / 4`: the forked graph as both graphs

The state of the search from three chain edges that has the forked graph of the spoke `3333` as
both graphs is settled, as no lattice has these graphs.

## Main results

* `FarTopology.Subfactor.settles_doubleFork`: a state with these graphs is settled.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- A state with the forked graph as both graphs behind fewer than four chain edges is settled. -/
theorem settles_doubleFork {r : ℕ} (hr : r < 4) {s : List LevelUnits}
    (hs : doubleForkLeaf s = true) : Settles.{u} r s := by
  refine settles_of_false fun _ _ _ _ _ L hst _ _ _ m _ _ lv lv' _ hm _ _ _ h => ?_
  obtain rfl : m = 0 := hm.resolve_right (by omega)
  exact false_of_doubleForkLeaf hst h hs

end FarTopology.Subfactor
