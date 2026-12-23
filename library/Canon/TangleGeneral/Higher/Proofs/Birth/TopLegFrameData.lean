import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegFrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegFrame

/-!
# The frame data of the new leg at the top axis

At the top axis the data at the inflections of the new leg restrict to top births allowed by the
slopes of all the matrices, so beside their readings at the families contracted across they are
data for the frames of the straight move there, for any further margins of the magnification.

## Main results

* `TangleGeneral.Higher.isTopFrameData_birthLeg`: **the data.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hp : (p : ℕ) = m + 1) {a₀ : ι} (hg : g a₀ = 1)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))
  (flat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

include hp hg hax in
/-- **At the top axis the data at the inflections of the new leg are data for the frames of the
straight move.** -/
theorem isTopFrameData_birthLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    IsTopFrameData ax g p ((squeezeAgainMap T
        (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat)).app L z)
      (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall flat hflat z)
      (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      (birthLegProfile h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      (birthLegScale h (Nat.le_add_left 1 m) hπ hB hBP hall flat hflat z) where
  toIsInflectionData := isInflectionData_birthLeg h (Nat.le_add_left 1 m) hπ hB hBP hall T flat
    hflat z hax
  restriction := exists_topRestriction_legBirthData
    (birthNewMap h (Nat.le_add_left 1 m) hπ (isOpenCondition_isPairClass g p) hB
      (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _) (Nat.le_add_left 1 m)
    (hasMemberCharts_birthNewMap h (Nat.le_add_left 1 m) hπ _ hB _)
    (descends_birthNewMap h (Nat.le_add_left 1 m) hBP hπ _ hB _ hall)
    (exists_memberChart_birthNewMap h (Nat.le_add_left 1 m) hπ hB) hp hg hax z

end TangleGeneral.Higher

end
