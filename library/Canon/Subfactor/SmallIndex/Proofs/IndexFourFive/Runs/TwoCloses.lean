import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFourFiveRuns.Two
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Dead

/-!
# The search from 2 chain edges below index five closes

Each state of the table has all its children among the leaves and the later states, checked by
the kernel.

## Main results

* `SmallIndexSubfactors.closesWith_fourFiveStatesTwo`: the table closes.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- **The table from 2 chain edges closes.** -/
theorem closesWith_fourFiveStatesTwo :
    closesWith 4 (searchFilters 5 1)
      (fun s => stillChain 2 (s.map LevelUnits.leftRows) || fourFiveLeaf 3 2 s)
      (chainState 2 :: fourFiveStatesTwo) = true := by
  simp only [searchFilters, fourFiveStatesTwo, fourFiveBranchesTwo, List.map, closesWith,
    entryCloses_inter_assocFilters 4 (normFilters 5 1)
      (assocFilters.inter (normFilters 5 1)) fun _ => rfl, Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

end SmallIndexSubfactors
