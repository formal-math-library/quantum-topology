import Canon.TangleGeneral.Higher.Proofs.Meets.JetForms
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadingFrames

/-!
# The frames of the jets of a meet

Below the top axis the rows of the slopes of a meet are the last rows of the frame after its
matrices.  So the frames with vectors on which all slopes pair positively are the frames of the
meet when the coordinates are unchanged in one slope, and the frame of a jet is one of them.

## Main results

* `TangleGeneral.Higher.pairedFrames_eq_meetFrames`: **the paired frames are those of the meet.**
* `TangleGeneral.Higher.mem_pairedFrames_of_mem_matchedData`: the frames of matched data.
* `TangleGeneral.Higher.IsMeetJet.mem_meetFrames`: **the frame of a jet is a frame of the meet.**
-/

open Matrix Set

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The frames of matched data have vectors on which all slopes pair positively. -/
theorem mem_pairedFrames_of_mem_matchedData {k n j : ℕ} {ι : Type*} [Nonempty ι] {hj : j ≤ n}
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {q : JetData k n}
    (h : q ∈ matchedData hj g) : q.1 ∈ pairedFrames hj g := by
  obtain ⟨β, hβ⟩ := h.2
  exact ⟨_, (IsMatchedForm.isMeetForm (R := fun i ↦ jetRows hj (g i) q.1) hβ).2⟩

variable {k n : ℕ} {ι : Type*} {p : Fin (n + 2)} {hj : (p : ℕ) + 1 ≤ n + 1}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- The rows of a slope are the last rows of the frame after its matrix. -/
theorem jetRows_eq_readingMeetRows (e : rowCount p = (p : ℕ) + 1)
    (G : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    jetRows hj G D = (readingMeetRows p G D).submatrix (Fin.cast e.symm) id := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [readingMeetRows, jetRows, lastRows, Matrix.submatrix_apply, id_eq]
  exact congrArg (fun r ↦ (G * D.toLinearMap.toMatrix') r b)
    (Fin.ext (by simp [slopeRow]; omega))

/-- Dual framings by linear maps or by vectors, in the numbers of the rows. -/
theorem exists_isMeetDual_iff {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {q : ℕ}
    (e : rowCount p = q) :
    (∃ L, IsMeetDual p g D L) ↔ ∃ V : Matrix (Fin (n + 2)) (Fin q) ℝ, ∀ i c, c ≠ 0 →
      0 < ((readingMeetRows p (g i) D).submatrix (Fin.cast e.symm) id * V) *ᵥ c ⬝ᵥ c := by
  subst e
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L.toLinearMap.toMatrix', fun i c hc ↦ ?_⟩,
    fun ⟨V, hV⟩ ↦ ⟨LinearMap.toContinuousLinearMap (Matrix.toLin' V), fun i c hc ↦ ?_⟩⟩
  · simpa [meetPairing_eq, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec] using hL i c hc
  · simpa [meetPairing_eq, ← mulVec_mulVec] using hV i c hc

/-- **The paired frames are the frames of the meet.** -/
theorem pairedFrames_eq_meetFrames (hone : ∃ i, g i = 1) :
    pairedFrames hj g = meetFrames p g := by
  have e : rowCount p = (p : ℕ) + 1 := rowCount_of_le (Nat.succ_le_succ_iff.1 hj)
  refine Set.ext fun D ↦ ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨_, hL⟩ ↦ ?_⟩
  · obtain ⟨L, hL⟩ := (exists_isMeetDual_iff (g := g) (D := D) e).2
      ⟨V, fun i c hc ↦ by simpa only [← jetRows_eq_readingMeetRows (hj := hj) e] using hV i c hc⟩
    exact ⟨isOntoRows_of_isMeetDual hone hL, L, hL⟩
  · obtain ⟨V, hV⟩ := (exists_isMeetDual_iff (g := g) (D := D) e).1 hL
    exact ⟨V, fun i c hc ↦ by
      simpa only [← jetRows_eq_readingMeetRows (hj := hj) e] using hV i c hc⟩

/-- **The frame of a jet of a meet is a frame of the meet.** -/
theorem IsMeetJet.mem_meetFrames {q : JetData k (n + 1)} (h : IsMeetJet hj g q)
    (hone : ∃ i, g i = 1) : q.1 ∈ meetFrames p g := by
  have : Nonempty ι := ⟨hone.choose⟩
  exact pairedFrames_eq_meetFrames (hj := hj) hone ▸
    mem_pairedFrames_of_mem_matchedData ⟨h.pos, h.exists_matched⟩

end TangleGeneral.Higher

end
