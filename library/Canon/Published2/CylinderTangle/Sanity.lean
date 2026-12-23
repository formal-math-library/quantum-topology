/-
Tests for the identity tangle of the cylinder.
-/
import Canon.Published2.CylinderTangle
import Canon.Skein.RelativeKauffman.Sanity

/-!
# Tests for the identity tangle of the cylinder

Over one upper framed point and the framed point under it the identity tangle is the flat band
between them, and without framed points it is empty.  It consists of the chords over the framed
points.  Stacked on itself it is itself, and up to isotopy it is a unit on both sides for stacking.
For every `n` there are `n` framed points at the top and `n` under them at the bottom, and the
identity tangle over them is a tangle with these ends.
-/

namespace Published2.CylinderTangle.Sanity

open Set Skein
open scoped Manifold

/-- The identity tangle consists of the points of the chords over the framed points. -/
theorem identity_eq_chords {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    identity ξ =
      {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)} := by
  have key : ∀ (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      AffineMap.lineMap q !₂[q 0, -q 1, q 2] s = chordPoint (2 * s) q := by
    intro q s
    ext j
    fin_cases j <;> (simp [AffineMap.lineMap_apply, chordPoint]; try ring)
  ext p
  simp only [identity, mem_iUnion, mem_ofPred_eq, segment_eq_image_lineMap, mem_image, exists_prop,
    key]
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    exact ⟨i, t, ht, 2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    exact ⟨i, t, ht, s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      rw [mul_div_cancel₀ s two_ne_zero]⟩

/-- **The identity tangle on one strand is the flat band.**  The framed points are the intervals of
half-width `w` about the height `c` on the top line and on the bottom line. -/
theorem identity_points (c : ℝ) {w : ℝ} (hw : 0 < w) :
    identity (StackBand.points c w) = {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c| ≤ w} := by
  rw [identity_eq_chords]
  refine Subset.antisymm ?_ fun p ⟨h0, h1, h2⟩ => ?_
  · rintro _ ⟨i, t, ht, s, hs, rfl⟩
    have hwt : |w| * |t| ≤ w := by
      rw [abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
    have hs' : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    fin_cases i
    · exact ⟨by simp [chordPoint, StackBand.points], by simpa [chordPoint, StackBand.points],
        by simpa [chordPoint, StackBand.points]⟩
    · exact ⟨by simp [chordPoint, StackBand.points],
        by simpa [chordPoint, StackBand.points, abs_sub_comm s 1],
        by simpa [chordPoint, StackBand.points]⟩
  · refine ⟨0, (p 2 - c) / w, abs_le.1 ?_, 1 - p 1, ⟨by linarith [(abs_le.1 h1).2],
      by linarith [(abs_le.1 h1).1]⟩, ?_⟩
    · rw [abs_div, abs_of_pos hw]
      exact div_le_one_of_le₀ h2 hw.le
    · ext j
      fin_cases j
      · simp [chordPoint, StackBand.points, h0]
      · simp [chordPoint, StackBand.points]
      · simp [chordPoint, StackBand.points, mul_div_cancel₀ _ hw.ne']

/-- Without framed points the identity tangle is the empty tangle. -/
theorem identity_fin_zero (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) : identity ξ = ∅ := by
  simp [identity]

/-- **The identity tangle stacked on itself is the identity tangle.** -/
theorem isStacking_identity {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) :
    IsStacking ξ ξ (identity ξ) (identity ξ) (identity ξ) := by
  rw [identity_eq_chords]
  exact isStacking_chords hξ hline hmirror

/-- **The identity tangle is a unit for stacking**: a tangle stacked on it, and it stacked on a
tangle, are isotopic to the tangle. -/
theorem relIsotopic_identity {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L K : Set (EuclideanSpace ℝ (Fin 3))}
    (rL : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ L)
    (rK : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ K)
    (h : IsStacking ξ ξ L (identity ξ) K ∨ IsStacking ξ ξ (identity ξ) L K) :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ⟨K, rK⟩ ⟨L, rL⟩ := by
  rw [identity_eq_chords] at h
  exact h.elim (IsStacking.relIsotopic_chords rL rK).1 (IsStacking.relIsotopic_chords rL rK).2

/-- **The identity tangle on `n` strands.**  For every `n` there are `2 n` framed points of the
cylinder over which the identity tangle is a tangle. -/
theorem exists_isRelLink_identity (n : ℕ) :
    ∃ ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3),
      IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ ∧
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder ξ (identity ξ) := by
  obtain ⟨ξ, L, hξ, hL, rfl, -⟩ := exists_isStacking_chords n
  exact ⟨ξ, hξ, by rwa [identity_eq_chords]⟩

end Published2.CylinderTangle.Sanity
