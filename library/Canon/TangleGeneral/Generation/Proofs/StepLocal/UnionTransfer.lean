import Canon.TangleGeneral.Continuous.Proofs.ClopenCondition
import Canon.TangleGeneral.Smoothing.Proofs.PointsModel

/-!
# From continuous families with one of two conditions to smooth ones

Let two conditions on marked members be such that the smooth families with either, and with both,
model the continuous ones.  Then so do the families all with one or all with the other, so when
these continuous families include locally in all families of marked members, the marked curves all
of whose members have one or all the other include locally in the curves read by those members.

## Main results

* `TangleGeneral.Generation.isLocal_homOfLE_of_two`: the transfer.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : PointCondition k} (hP : IsLocalCondition P)
  {G : MarkCondition k 1 (Fin (k + 1) → ℝ)} (hG : G.IsOpenCondition) (hread : IsReadBy P G)

include hread in
/-- **The transfer.** When the smooth families of marked members with either of two conditions,
and with both, model the continuous ones, and the continuous families all with one or all with
the other include locally in all, so do the marked curves with such members. -/
theorem isLocal_homOfLE_of_two {A : Sub (Marked k)} (hA : A ≤ pointsSub P hP)
    {Y : Sub (markedCutModel G (baseMap 0 k 1)).diagram}
    (Q Q' : ∀ {K : Fin (k + 1) → ℕ}, TangMember (markProj (baseMap 0 k 1) (Fin (k + 1) → ℝ)) K →
      Prop)
    (hQ : ∀ K : Fin (k + 1) → ℕ,
      Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG (baseMap 0 k 1) K) Q))
    (hQ' : ∀ K : Fin (k + 1) → ℕ,
      Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG (baseMap 0 k 1) K) Q'))
    (hboth : ∀ K : Fin (k + 1) → ℕ, Canon.IsWeakEquivalence
      (restrictPointwise (markedModel G hG (baseMap 0 k 1) K) fun a ↦ Q a ∧ Q' a))
    (hmem : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((Marked k).obj K).obj L), (pointsSub P hP).Mem σ → (A.Mem σ ↔
        (∀ s, Q (simplexMembers (n := 1) (MarkedSimplex.toLabelled σ) s)) ∨
          ∀ s, Q' (simplexMembers (n := 1) (MarkedSimplex.toLabelled σ) s)))
    (hY : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (v : ((markedCutModel G (baseMap 0 k 1)).diagram.obj K).obj L),
      Y.Mem v ↔ (∀ s, Q (v.1 s)) ∨ ∀ s, Q' (v.1 s))
    (hloc : IsLocal Y.ι) : IsLocal (Sub.homOfLE hA) := by
  let F := fun K : (Fin (k + 1) → SimplexCategory)ᵒᵖ ↦
    markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len
  exact isLocal_homOfLE_of_restrict hA F
    (fun K ↦ smoothPointwiseSub (F K) Q ⊔ smoothPointwiseSub (F K) Q')
    (fun K ↦ pointwiseSub (F K) Q ⊔ pointwiseSub (F K) Q')
    (fun _ _ _ hv ↦ hv.imp (fun h s ↦ h (stdToExt s)) fun h s ↦ h (stdToExt s))
    (fun K ↦ isWeakEquivalence_restrictSub_sup (hQ _) (hQ' _) (hboth _))
    (pointsToDiagram hG hread) (pointsSmoothIso hG hread) (markedContIso hG)
    (pointsToDiagram_app hG hread) (fun K L σ ↦ hmem σ.1 σ.2) (fun K L v ↦ hY v) hloc

end TangleGeneral.Generation
