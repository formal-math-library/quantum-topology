import Canon.TangleGeneral.Higher.Proofs.Birth.LegStraightMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkFront

/-!
# The margins by which the new leg of the births flattens

At the first map of the new leg the margins of the contraction along the axis, of moving the marks
and of the straight move, with the slopes of all the matrices of the class, leave nothing free: they
are margins closed upwards, and what they allow is what the stages of the leg ask.

## Main definitions

* `TangleGeneral.Higher.birthLegFlat`: **the margins.**

## Main results

* `TangleGeneral.Higher.isUpperSet_birthLegFlat`: they are closed upwards.
* `TangleGeneral.Higher.birthLegFlat_le`: they allow what the axes and the marks ask.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Fintype ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)

/-- **The margins by which the leg flattens**: those of the contraction along the axis, of moving
the marks and of the straight move at its first map. -/
def birthLegFlat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ :=
  let r := birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _)
  legFlat r
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g p) (exists_memberChart_birthNewMap h hn hπ hB)
    (legStraightMargins r (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
      (exists_memberChart_birthNewMap h hn hπ hB) hg hax hi)
    (isUpperSet_legStraightMargins r (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
      (exists_memberChart_birthNewMap h hn hπ hB) hg hax hi)

/-- **They are closed upwards.** -/
theorem isUpperSet_birthLegFlat ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (birthLegFlat h hn hπ hB hBP hall hg hax hi).Allows z s Λ} :=
  isUpperSet_legFlat (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g p) (exists_memberChart_birthNewMap h hn hπ hB) _ _ z s

/-- **They allow what the axes and moving the marks ask.** -/
theorem birthLegFlat_le ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) (Λ : ℝ)
    (hΛ : (birthLegFlat h hn hπ hB hBP hall hg hax hi).Allows z s Λ) :
    (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ ∧
      (birthMarkMargins h hn hπ hB hBP hall).Allows z s Λ :=
  have e := legFlat_spec (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB
      (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g p) (exists_memberChart_birthNewMap h hn hπ hB) _ _ z s Λ hΛ
  ⟨e.1, e.2.1⟩

end TangleGeneral.Higher
