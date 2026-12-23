import Canon.TangleGeneral.Continuous.Proofs.Marked.OpenModel
import Canon.TangleGeneral.Higher.Proofs.Models.OpenTransfer
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MarkedLocal
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MiddleOne

/-!
# One new point is local in a class within the middle of a step

In a class within the middle of a step a member is in the middle with at most one new point when
it has at most one new point.  This is open along families and the continuous families with at
most one new point include locally in all, so the tangles with one new point include locally in
those of the class.  So a smaller class of tangles with one new point, such as those with Morse
charts on the centred boxes, which includes locally in the class includes locally in them.

## Main results

* `TangleGeneral.Higher.middleOneSub_congr`: only the part of a class in the middle matters.
* `TangleGeneral.Higher.isLocal_middleOneSub_le`: one new point is local in the class.
* `TangleGeneral.Higher.isLocal_morseChartSub_le_middleOneSub`: Morse charts among one new point.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)}

/-- The middle of a step in a class depends only on the part of the class in the middle. -/
theorem middleOneSub_congr {G' : MarkCondition k (n + 1) (Mark k n)}
    (h : ∀ {U e w}, (middleCondition k n j).Good U e w → (G'.Good U e w ↔ G.Good U e w)) :
    middleOneSub j π G' = middleOneSub j π G :=
  Sub.ext fun {_ _} _ ↦ and_congr_right fun hm ↦ or_congr_right <| and_congr_right fun _ ↦
    ⟨fun hz s e w hw ↦ (h (hm s e w hw)).1 (hz s e w hw),
      fun hz s e w hw ↦ (h (hm s e w hw)).2 (hz s e w hw)⟩

/-- The tangles with Morse charts have one new point in the middle. -/
theorem morseChartSub_le_middleOneSub
    (hmid : ∀ {U e w}, G.Good U e w → (middleCondition k n j).Good U e w) :
    morseChartSub π G (filtrationCondition k n j) j ≤ middleOneSub j π G :=
  fun _ _ z h ↦ ⟨markedSub_mono hmid z h.1, h.2.imp_right fun hc ↦ ⟨hc.1, h.1⟩⟩

variable (hG : G.IsOpenCondition)
  (hmid : ∀ {U e w}, G.Good U e w → (middleCondition k n j).Good U e w)
  (hG₀ : ∀ {U e w}, (filtrationCondition k n j).Good U e w → G.Good U e w)
include hG hmid

/-- **One new point is local** in an open class within the middle of a step. -/
theorem isLocal_middleOneSub_le : IsLocal (Sub.homOfLE (middleOneSub_le (π := π) hG₀)) := by
  refine isLocal_homOfLE_markedSub_of_restrict hG
    (fun _ μ ↦ IsMiddleOne j μ.base (markValue μ)) _
    (fun _ hz ↦ mem_middleOneSub_iff hz) (fun v ↦ ?_)
    (fun _ ↦ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition hG
      isOpenMemberCondition_isMiddleOne)
    (isLocal_atMostOneSub_markedCutModel hG (isRegridInvariant_isNewPointIn G _ π)
      (isSparse_isNewPointIn_middle hmid (isOpenCondition_filtrationCondition k n j)))
  exact forall_congr' fun s ↦ isMiddleOne_iff.trans
    ⟨fun h e he e' he' ↦ (h e he e' he').2,
      fun h e he e' he' ↦ ⟨fun z hz ↦ hmid (v.2.2 s e z hz), h e he e' he'⟩⟩ |>.symm

/-- **Morse charts are local among one new point**, when they are local in the class. -/
theorem isLocal_morseChartSub_le_middleOneSub
    (hloc : IsLocal (Sub.homOfLE
      ((morseChartSub_le_middleOneSub (π := π) hmid).trans (middleOneSub_le hG₀)))) :
    IsLocal (Sub.homOfLE (morseChartSub_le_middleOneSub (π := π) hmid)) :=
  IsLocal.of_comp_right (isLocal_middleOneSub_le hG hmid hG₀) hloc

end TangleGeneral.Higher
