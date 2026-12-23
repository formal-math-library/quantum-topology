import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFourFiveRuns.Four
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Dead

/-!
# The search from 4 chain edges below index five closes

Each state of the table has all its children among the leaves and the later states, checked by
the kernel.

## Main results

* `SmallIndexSubfactors.closesWith_fourFiveStatesFour`: the table closes.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- **The table from 4 chain edges closes.** -/
theorem closesWith_fourFiveStatesFour :
    closesWith 4 (searchFilters 5 1)
      (fun s => stillChain 4 (s.map LevelUnits.leftRows) || fourFiveLeaf 3 4 s)
      (chainState 4 :: fourFiveStatesFour) = true := by
  simp only [searchFilters, fourFiveStatesFour, fourFiveBranchesFour, List.map, closesWith,
    entryCloses_inter_assocFilters 4 (normFilters 5 1)
      (assocFilters.inter (normFilters 5 1)) fun _ => rfl, Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

end SmallIndexSubfactors
