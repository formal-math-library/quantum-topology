import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegReached
import Canon.TangleGeneral.Higher.Proofs.Meets.LegReading
import Canon.TangleGeneral.Higher.Proofs.Meets.LegWalls

/-!
# The middle of a meet reads the turns by weak equivalences

Below the top axis the new leg of the births of a meet is reached from the squeeze, with frames of
straight moves at the data at the inflections over walls at any numbers above the ends.  So the
middle of the meet reads the turns at every slot by a weak equivalence.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading`: **the middle of a meet.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open HigherCat (cellIndex)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open TangleGeneral.Continuous

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- **Below the top axis the middle of a meet reads the turns at every slot by a weak
equivalence.** -/
theorem isWeakEquivalence_meetSlot_reading (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1)
    {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (t : OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
              (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
              IsStarMember d ⊓
            newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
          newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      meetMiddleReading hone d) := by
  obtain ⟨a₀, hg⟩ := hone
  let h := isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
    (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hπ : ∀ x : PUnit.{1}, (baseMap 0 k (m + 2) x).toSubmodule = basePlane 0 k (m + 2) :=
    fun _ ↦ toSubmodule_baseGrass
  have hB := formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) (g := g) (p := p) (s := s) hπ
  have hall : markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)) ≤
      markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) (baseMap 0 k (m + 2)) :=
    markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet h a₀.2)
  have hi : (p : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ hp
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by simp; omega
  let T := SimplexData.self (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))) IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet
  let flat := birthLegFlat (g := fun i : s ↦ g i) (d := d) h hn hπ hB (fun _ h ↦ h) hall hg hax hi
  let hflat := isUpperSet_birthLegFlat (g := fun i : s ↦ g i) (d := d) h hn hπ hB (fun _ h ↦ h)
    hall hg hax hi
  have hdata := fun {L : SimplexCategoryᵒᵖ} z ↦ isFrameData_birthLeg (L := L) h hn hπ hB
    (fun _ h ↦ h) hall T flat hflat z hax hg hi
  have hnat := fun {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') z x ↦
    birthLegData_map h hn hπ hB (fun _ h ↦ h) hall flat hflat z f x
  have hprof := fun {L : SimplexCategoryᵒᵖ} z x ↦ birthLegProfile_eq_foldValue (L := L) h hn hπ hB
    (fun _ h ↦ h) hall T flat hflat z x
  exact isWeakEquivalence_meetSlot_reading_of_frameData T
    (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB (fun _ h ↦ h) hall T flat hflat))
    (birthLegMark h hn hπ hB (fun _ h ↦ h) hall flat hflat)
    (fun f z x ↦ birthLegMark_map h hn hπ hB (fun _ h ↦ h) hall flat hflat f z x)
    hdata hnat _
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h fun _ h ↦ h) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB (fun _ h ↦ h) hall T flat hflat fun _ ↦ 1))
    hg
    (fun z ↦ isStraightStart_birthLeg h hn hπ hB (fun _ h ↦ h) hall T hg hax hi hdata hprof z)
    hv hv₂ hv₃ hlast
    (fun z r ↦ sideOf_startPoint_birthLeg h hn hπ hB (fun _ h ↦ h) hall T hg hax hi hdata hnat
      hprof z r)
    (fun u u' hu {L} w z ↦ isPlanePlaced_birthLegWalls h hn hπ hB (fun _ h ↦ h) hall T hg hax hi
      hdata hnat hprof u u' hu w z)
    (fun u u' hu {L} w z ↦ frameGraph_birthLegWalls_mem h hn hπ hB (fun _ h ↦ h) hall T hg hax hi
      hdata hnat hprof
      (fun z x _ _ _ ht hY hc c₀ μ₀ ↦
        mem_boundSet_birthLeg h hn hπ hB (fun _ h ↦ h) hall T z hax hg hi x ht hY hc c₀ μ₀)
      u u' hu w z)
    (fun u u' {L} z x _ hY ↦
      mem_boundSet_axisPoint_birthLegWalls h hn hπ hB (fun _ h ↦ h) hall T hg hax hi u u' z x hY)
    (fun u u' hu ↦ isReached_birthLegFrames h hn hπ hB (fun _ h ↦ h) hall T hg hax hi u u' hu) t

end TangleGeneral.Higher

end
