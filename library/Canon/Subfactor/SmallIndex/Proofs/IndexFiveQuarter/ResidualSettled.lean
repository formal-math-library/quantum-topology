import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedSettled
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.SelfPairLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.WeedsSettled

/-!
# Index up to `21 / 4`: the states at which the search stops are settled

The weeds, tails and finished states at which the searches stop are settled.

## Main results

* `FarTopology.Subfactor.settles_fiveQuarterResidual`: all are settled.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- **All states at which the search stops are settled.** -/
theorem settles_fiveQuarterResidual :
    ∀ r ∈ List.range' 2 4, ∀ s ∈ fiveQuarterResidual r, Settles.{u} r s :=
  settles_residual (fun _ => settles_fiveQuarterWeedsTwo)
    (fun _ => settles_fiveQuarterWeedsThree) (fun _ => settles_fiveQuarterWeedsFour)
    (fun _ => settles_fiveQuarterWeedsFive)
    (fun _ => settles_fiveQuarterFinishedTwo settles_finishedTwo_selfPair)
    (fun _ => settles_fiveQuarterFinishedThree) (fun _ => settles_fiveQuarterFinishedFour)
    fun _ => settles_fiveQuarterFinishedFive

end FarTopology.Subfactor
