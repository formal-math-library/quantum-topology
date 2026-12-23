import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStar
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartFold

/-!
# The axis of the start in the box

The axis of a straight move at the time zero is the chord at scale `0` of the fold about the centre,
at the values of the fold.  So where the chords keep the boxes and the new intervals before the
axis hold the old ones, the axis over the span of the fold of the profile is in the box, as walls
out ask.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.axisPoint_zero_eq_chordPoint`: the axis is the chord.
* `TangleGeneral.Higher.IsStraightFrame.axisPoint_zero_mem`: **it is in the box.**
-/

open Matrix Set HigherBord
open CobordismLow.Sites (spanFold)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ b, IntSimplex (K' b) l}
  {ζ T : (Fin (l + 1) → ℝ) → ℝ}
  (he : IsAlongEnd p σ ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J) {s : ExtSimplex l}
  (hc : ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
  (hT : T s.1 = 0)
include h hax hn hR hp he hc hT

/-- **At the time zero the axis is the chord at scale `0`** of the fold, at its values. -/
theorem IsStraightFrame.axisPoint_zero_eq_chordPoint {Y : ℝ}
    (hY : Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) :
    F.axisPoint ax 0 Y s.1 = chordPoint σ ζ T (Y, s) := by
  obtain ⟨D, ψ, G, sg, g, hprof, hcax, hcs, hspeed, -⟩ :=
    h.exists_startChart hax hn hR hp he hc
  obtain ⟨hY₁, hY₂⟩ := hprof Y hY
  have hc₀ := (hprof _ hc).1
  have hz := h.lift_axis_pos hax hn hR 0 s
  refine funext fun b ↦ ?_
  rw [chordPoint, hT, axisChord, if_pos rfl, ← (g.axisCurve_eventuallyEq hn hc₀).eq_of_nhds,
    ← (g.axisCurve_eventuallyEq hn hc₀).deriv_eq, ← hspeed, ← hcs]
  simp only [StraightFrame.axisPoint, StraightFrame.unitSpeed, hcax]
  induction b using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last, (foldPoint_axisDir hn g hY₁).1, g.last_eq _ hY₁, ← hY₂]
    simp [StraightFrame.profileAt, pieceClock_zero]
  | cast r =>
    simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **The axis over the span of the fold is in the box**, where the chords keep the boxes and the
new intervals before the axis hold the old ones. -/
theorem IsStraightFrame.axisPoint_zero_mem (hbox : ChordKeepsBox σ J ζ T)
    (hrows : ∀ b, b < axisDir k n →
      (J b).a 0 s ≤ (σ.I b).a 0 s ∧ (σ.I b).b (Fin.last _) s ≤ (J b).b (Fin.last _) s)
    {Y : ℝ}
    (hY : Y ∈ spanFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) s) :
    (F.axisPoint ax 0 Y s.1, s) ∈ boxFamily J := by
  have hY₀ : Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) := hY 0
  have hY₁ : F.profile (Y, s.1) ∈
      Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) := hY 1
  rw [h.axisPoint_zero_eq_chordPoint hax hn hR hp he hc hT hY₀, hbox s Y hY₀]
  obtain ⟨D, ψ, G, sg, g, hprof, -⟩ := h.exists_startChart hax hn hR hp he hc
  obtain ⟨hD, hG⟩ := hprof Y hY₀
  have hmem : Y ∈ foldSet σ s := (mem_foldSet_iff hn g).2 hD
  obtain ⟨hyM, -, hyax⟩ := foldPoint_mem (σ := σ) (z := (Y, s)) hmem
  intro b
  by_cases h₁ : b = Fin.last (k + n)
  · subst h₁
    dsimp only
    rw [(foldPoint_axisDir hn g hD).1, g.last_eq _ hD, ← hG]
    exact hY₁
  by_cases h₀ : b = axisDir k n
  · subst h₀
    dsimp only
    rw [hyax]
    exact hY₀
  have hlt : b < axisDir k n := by
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 h₁
    have h₂ := Fin.val_ne_of_ne h₀
    simp [axisDir] at h₂
    exact Fin.lt_def.2 (by simp [axisDir]; omega)
  exact Ioo_subset_Ioo (hrows b hlt).1 (hrows b hlt).2 (mem_Ioo.2 (σ.subset_box _ hyM b))

end TangleGeneral.Higher
