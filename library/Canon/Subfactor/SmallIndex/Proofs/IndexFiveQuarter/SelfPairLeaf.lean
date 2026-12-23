import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwoSelfPair.Leaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled

/-!
# Index up to `21 / 4`: the smaller graph of `2D2` with itself is settled

The finished state from two chain edges with the smaller graph of the `2D2` pair as both graphs is
the truncation of no standard λ-lattice.

## Main results

* `FarTopology.Subfactor.settles_twoDTwoSelfLeaf`: such states are settled.
* `FarTopology.Subfactor.settles_finishedTwo_selfPair`: the state itself.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- A state with the smaller graph of `2D2` as both graphs is settled. -/
theorem settles_twoDTwoSelfLeaf {r : ℕ} (hr : r < 4) {s : List LevelUnits}
    (hs : twoDTwoSelfLeaf s = true) : Settles.{u} r s := by
  refine settles_of_false fun _ _ _ _ _ L hst _ _ _ m _ _ _ _ _ hmr _ _ _ h => ?_
  obtain rfl : m = 0 := hmr.resolve_right (by omega)
  exact false_of_twoDTwoSelfLeaf hst h hs

/-- The finished state from two chain edges with this pair of graphs is settled. -/
theorem settles_finishedTwo_selfPair :
    Settles.{u} 2 (chainState 2 ++ Subf.fiveQuarterFinishedTwo.getD 29 []) :=
  settles_twoDTwoSelfLeaf (by norm_num) (by decide +kernel)

end FarTopology.Subfactor
