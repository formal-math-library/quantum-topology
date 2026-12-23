import Canon.TangleGeneral.Continuous.Proofs.Marked.OpenModel
import Canon.TangleGeneral.Higher.Proofs.Models.OpenTransfer
import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredOpen
import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredSmooth
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchMiddle
import Canon.TangleGeneral.Higher.Proofs.StepLocal.RobustPatch

/-!
# The class of the step of Morse points is local

In an open class inside the middle of a step of index `j` in which, below the top index, the data
are those of before the step or positive where the rows are stationary, the tangles of the class
of the step are those all whose members are old or patched between the centres of their outer
intervals.  The continuous families of such members are the robust families of old or patched
members, which include locally in all, and smooth families model them, the condition being open.
So the class of the step includes locally in the class.

## Main results

* `TangleGeneral.Higher.isLocal_morseChartSub`: the locality of the step.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)}

/-- **The Morse points of a step:** in an open class inside the middle of a step of index `j`
with positive data where the rows are stationary, the class of the step includes locally. -/
theorem isLocal_morseChartSub (hG : G.IsOpenCondition) (hj : j ≤ n + 1)
    (hmid : ∀ {U e w}, G.Good U e w → (middleCondition k n j).Good U e w)
    (hrows : j ≤ n → ∀ {U e w}, G.Good U e w →
      HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsInFiltration j ∨
        ∀ u, u ≠ 0 → (∀ i : Fin j, J.slope u (rowDir i) = 0) → 0 < J.hessian u u) U e w) :
    IsLocal (Sub.homOfLE (PointMarking.onePointSub_le
      (isCentreCondition_hasMorseCharts (G₀ := filtrationCondition k n j) j) :
        morseChartSub π G (filtrationCondition k n j) j ≤ markedSub G π)) :=
  isLocal_homOfLE_markedSub_of_restrict hG
    (fun _ μ ↦ IsOldOrCentred (filtrationCondition k n j) j μ.base (markValue μ))
    _ (fun _ hσ ↦ mem_morseChartSub_iff hmid hj hσ)
    (Y := (markedCutModel G π).trimming.robustUnion
      (oldOrPatchedSub π G (filtrationCondition k n j) j))
    (fun v ↦ mem_robustUnion_oldOrPatchedSub_iff v)
    (fun _ ↦ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition hG
      isOpenMemberCondition_isOldOrCentred)
    (isLocal_robustUnion_oldOrPatchedSub_middle hmid hrows hG)

end TangleGeneral.Higher
