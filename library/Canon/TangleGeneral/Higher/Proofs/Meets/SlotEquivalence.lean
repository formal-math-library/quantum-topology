import Canon.Lemmas.HigherCat.KanFibration
import Canon.TangleGeneral.Higher.Proofs.Meets.JetSlot
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotMoves
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotTilt

/-!
# A slot in a meet is read by a weak equivalence

Over the saddle graphs of a slot with chosen ends and scales forgetting the choices is a weak
equivalence, and homotopic to the last stage of straightening.  If this stage factors through the
families of the slot of jets, then, as these are read by all turns of the meet, so is the slot.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_slotTurnReading_of_factor`: **the reading of a slot is
  a weak equivalence when the last stage factors through jets.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle HigherCat CobordismGeneral
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (OffBoundary smoothPart)
open TangleGeneral.Continuous

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) (hp : (p : ℕ) ≤ m)
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K)

omit hp in
/-- The step of the filtration at a meet is good away from the horizontal points. -/
theorem isGoodOffHorizontal_meetStep :
    IsGoodOffHorizontal (baseMap 0 k (m + 1 + 1)) (filtrationCondition k (m + 1) ((p : ℕ) + 1)) :=
  isGoodOffHorizontal_classCondition _ _

omit hp in
/-- The step of the filtration at a meet lies in its middle. -/
theorem good_middleMeet_meetStep {U e v}
    (h : (filtrationCondition k (m + 1) ((p : ℕ) + 1)).Good U e v) :
    (middleMeet k (m + 1) g ((p : ℕ) + 1) s).Good U e v :=
  good_middleMeet_of_filtrationCondition h

include hp in
/-- The index of a meet below the top is among the indices. -/
theorem index_succ_le_meetTop : (p : ℕ) + 1 ≤ m + 1 + 1 := by omega

include hp in
/-- The index of a meet below the top is among those of the first cells. -/
theorem index_succ_le_meetIndex : (p : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ hp

/-- **The saddle graphs of a slot of the first cells.** -/
abbrev meetSaddles :
    SlotSaddles (SaddleSource.graphsProj (hasPatches_morseSlotSource
      (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetTop hp) t)) :=
  slotSaddles (@isGoodOffHorizontal_meetStep k m p)
    (@good_middleMeet_meetStep k m p g s)
    (index_succ_le_meetTop hp) t

/-- **Their paths of straightening in the meet.** -/
abbrev meetZoomPaths :
    SlotPaths ((meetSaddles (g := g) (s := s) hp t).scaledEnds (Nat.succ_le_succ hp) hone) :=
  (meetSaddles (g := g) (s := s) hp t).zoomPaths (Nat.succ_le_succ hp) hone fun _ y r z hz ↦
    restSlope_slotSaddles_eq_zero (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetIndex hp) t y r hz

/-- **Their moves of the marks.** -/
abbrev meetZoomMoves :
    SlotMoves (meetZoomPaths (g := g) (s := s) hone hp t) (Nat.succ_le_succ hp) :=
  (meetSaddles (g := g) (s := s) hp t).meetMoves (Nat.succ_le_succ hp) hone fun _ y r z hz ↦
    restSlope_slotSaddles_eq_zero (@isGoodOffHorizontal_meetStep k m p)
      (@good_middleMeet_meetStep k m p g s)
      (index_succ_le_meetIndex hp) t y r hz

/-- **A slot is read by a weak equivalence when the last stage of straightening factors through
the jets.** -/
theorem isWeakEquivalence_slotTurnReading_of_factor
    (e : pathRates (meetZoomPaths (g := g) (s := s) hone hp t) (Nat.succ_le_succ hp) ⟶
      jetSet p g s hp)
    (he : e ≫ jetToSlot hp hone t = pathStraightMap (meetZoomMoves (g := g) (s := s) hone hp t) 5) :
    Canon.IsWeakEquivalence (slotTurnReading (p := p) hone t) := by
  let S := meetSaddles (g := g) (s := s) hp t
  let hj := (Nat.succ_le_succ hp)
  have hq : Canon.IsWeakEquivalence (((S.withEnds hj).weightMargins hj hone).proj ≫
      (S.endMargins hj).proj ≫ SaddleSource.graphsProj _) :=
    (((S.withEnds hj).weightMargins hj hone).isWeakEquivalence_proj).comp
      ((S.isWeakEquivalence_endMargins_proj hj).comp (SaddleSource.isWeakEquivalence_graphsProj _))
  have hec : IsWeakEquivalence (e ≫ jetToSlot hp hone t) := by
    rw [he]
    exact ((Bridge.isWeakEquivalence_iff _).1
      ((isWeakEquivalence_pathForget _ _).comp hq)).of_homotopyClass_eq
        (mk_pathStraightMap_five _).symm
  have hcr : IsWeakEquivalence (jetToSlot hp hone t ≫ slotTurnReading hone t) := by
    rw [jetToSlot_slotTurnReading hp hone t]
    exact (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_meetJetSet_read hp hone)
  exact (Bridge.isWeakEquivalence_iff _).2 ((hec.of_comp_of_comp hcr).of_comp_left hcr)

end TangleGeneral.Higher

end
