import Canon.TangleGeneral.Continuous.Proofs.ClopenCondition
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member
import Canon.TangleGeneral.Smoothing.Proofs.PointsModel

/-!
# From continuous families of curves with one extremum to smooth ones

Marked curves with a condition at their horizontal points which is read by an open condition on
marked members restrict to the continuous families of such members by weak equivalences.  When
having one extremum of a given sign is open and closed along these families, and the families of
members with one extremum include locally in all of them, the marked curves with one extremum in
each member include locally in those with the condition.

## Main results

* `TangleGeneral.Generation.isLocal_homOfLE_of_oneExtremum`: the transfer.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {Q : PointCondition k} (hQ : IsLocalCondition Q)
  {G : MarkCondition k 1 (Fin (k + 1) → ℝ)} (hG : G.IsOpenCondition) (hread : IsReadBy Q G)

include hG hread in
/-- **The transfer.** Let `A` be the marked curves with a condition at their points each member
of which has one extremum of sign `ε`.  When having one is open and closed along continuous
families of marked members and these families include locally in all, `A` includes locally in
all marked curves with the condition. -/
theorem isLocal_homOfLE_of_oneExtremum (ε : ℝ) {A : Sub (Marked k)} (hA : A ≤ pointsSub Q hQ)
    (hclopen : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
      {v : P → (markedCutModel G (baseMap 0 k 1)).Member K},
      (markedCutModel G (baseMap 0 k 1)).IsFamily v →
        IsClopen {s | HasOneExtremum ε ((markedCutModel G (baseMap 0 k 1)).base (v s))})
    (hmem : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((Marked k).obj K).obj L), (pointsSub Q hQ).Mem σ → (A.Mem σ ↔
        ∀ s, HasOneExtremum ε ((stableTuple σ.toPBordSimplex).toFamily.member s)))
    (hloc : IsLocal ((markedCutModel G (baseMap 0 k 1)).oneExtremumSub ε).ι) :
    IsLocal (Sub.homOfLE hA) := by
  refine isLocal_homOfLE_of_clopen hA
    (fun K ↦ markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len)
    (fun _ a ↦ HasOneExtremum ε a.base) (fun _ ↦ fun hv ↦ hclopen hv)
    (fun _ _ _ h ↦ h) (pointsToDiagram hG hread) (pointsSmoothIso hG hread) (markedContIso hG)
    (pointsToDiagram_app hG hread) (fun K L σ ↦ ?_) (fun _ _ _ ↦ Iff.rfl) hloc
  exact hmem σ.1 σ.2

end TangleGeneral.Generation
