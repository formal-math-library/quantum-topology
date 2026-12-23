import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StraightWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomStar

/-!
# Moves over zoomed walls are placed

Walls out are taken by a zoom in each coordinate to intervals between which members far enough
after the zoom are walled, when the walls were far enough for this.  So a move of framings over
the zoomed walls is placed at all times, when its profiles are beyond the windows there.

## Main results

* `TangleGeneral.Higher.IsFar.isWalled_zoom_outPlaces`: **the members over zoomed walls.**
* `TangleGeneral.Higher.isWalledFold_zoom_out`: their profiles.
* `TangleGeneral.Higher.IsDualEnds.isPlanePlaced_zoom_out`: **the move over zoomed walls is
  placed.**
-/

open Set Function HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
  (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s)
  {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a)
  (hpos : ∀ w r, 0 < a w r)

/-- **Over zoomed walls the members are walled**, when the number of the walls is beyond what the
members ask and the window holds the zoomed walls of the axis and intervals of the last time. -/
theorem IsFar.isWalled_zoom_outPlaces {T : Type} [TopologicalSpace T] {sgn : ℝ}
    {Q : SaddlePath k n (ExtSimplex l) T} {W : AxisWindow (ExtSimplex l)} (hQ : Q.IsSaddle p sgn)
    {s : ExtSimplex l} {N₁ : ℝ} (hfar : IsFar p sgn Q W s N₁)
    (hbound : zoomFarBound (zoomBound (b s.1) (a s.1)) N₁ ≤ N s)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left s ≤ (-(M s + 1) - b s.1 r.castSucc) / a s.1 r.castSucc ∧
        (M s + 1 - b s.1 r.castSucc) / a s.1 r.castSucc ≤ W.right s)
    (hlast : W.low s ≤ ((J (Fin.last (k + n))).a 0 s - b s.1 (Fin.last (k + n))) /
        a s.1 (Fin.last (k + n)) ∧
      ((J (Fin.last (k + n))).b (Fin.last _) s - b s.1 (Fin.last (k + n))) /
        a s.1 (Fin.last (k + n)) ≤ W.high s) (τ : T) :
    ∃ B, IsWalled p (outPlaces p c J hN hM hN₀ hM₀).side B (Q.member (s, τ)
        (fun r j ↦ (zoomIntervals hb ha hpos
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).a j s)
        fun r j ↦ (zoomIntervals hb ha hpos
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).b j s) ∧
      B.left = W.left s ∧ B.right = W.right s := by
  set U := outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1 with hI
  have hz := fun r j ↦ zoomIntervals_eq hb ha hpos U r j s
  have hb' := fun r j ↦ outPlaces_bounds (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hQ.pos r j s
  refine hfar.exists_isWalled_zoom hQ τ (hpos s.1) (fun r j ↦ (U r).a j s)
    (fun r j ↦ (U r).b j s) _ _ hbound (fun r j ↦ (hz r j).1) (fun r j ↦ (hz r j).2)
    (fun r hr ↦ ?_) ?_ (fun r hr ↦ ⟨⟨((hb' r 0).2.1 hr).1, ((hb' r _).2.1 hr).2.1⟩,
      fun j ↦ ((hb' r j).2.1 hr).2.2⟩) fun r hr j ↦ (hb' r j).2.2 hr
  · rw [(hz _ _).1, (hz _ _).2]
    exact ⟨(haxis r hr).1.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right ((hb' r 0).1 hr).1 _) (hpos _ _).le),
      (div_le_div_of_nonneg_right (sub_le_sub_right ((hb' r _).1 hr).2 _) (hpos _ _).le).trans
        (haxis r hr).2⟩
  · rw [(hz _ _).1, (hz _ _).2]
    simpa [hI, outIntervals] using hlast

/-- **A profile over zoomed walls** avoids the intervals of the last time and is beyond them over
those of the axis, when it is beyond the window at the zoomed walls and its critical values are in
the zoomed gap. -/
theorem isWalledFold_zoom_out {T : Type} [TopologicalSpace T]
    {Q : SaddlePath k n (ExtSimplex l) T} (q : ExtSimplex l × T) {x₀ g₁ g₂ : ℝ}
    (hi : IsInflectedProfile (fun X ↦ Q.profile (X, q)) x₀)
    (hv : ∀ Y, deriv (fun X ↦ Q.profile (X, q)) Y = 0 → Q.profile (Y, q) ∈ Ioo g₁ g₂)
    (hwin : (zoomIntervals hb ha hpos J (Fin.last (k + n))).a 0 q.1 ≤ g₁ ∧
      g₂ ≤ (zoomIntervals hb ha hpos J (Fin.last (k + n))).b (Fin.last _) q.1)
    (hgap : ∀ j, (sideOf (c (Fin.last (k + n))) (J (Fin.last (k + n))) j = true →
        g₂ ≤ (zoomIntervals hb ha hpos J (Fin.last (k + n))).a j q.1) ∧
      (sideOf (c (Fin.last (k + n))) (J (Fin.last (k + n))) j = false →
        (zoomIntervals hb ha hpos J (Fin.last (k + n))).b j q.1 ≤ g₁))
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hlo : Q.profile ((-M q.1 - b q.1.1 ax.castSucc) / a q.1.1 ax.castSucc, q) ≤
      (zoomIntervals hb ha hpos J (Fin.last (k + n))).a 0 q.1)
    (hhi : (zoomIntervals hb ha hpos J (Fin.last (k + n))).b (Fin.last _) q.1 ≤
      Q.profile ((M q.1 - b q.1.1 ax.castSucc) / a q.1.1 ax.castSucc, q)) :
    IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side (Q.member q
      (fun r j ↦ (zoomIntervals hb ha hpos
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).a j q.1)
      fun r j ↦ (zoomIntervals hb ha hpos
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).b j q.1) := by
  set U := outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1 with hI
  have hzI := fun r j ↦ zoomIntervals_eq hb ha hpos U r j q.1
  have hzJ := fun j ↦ zoomIntervals_eq hb ha hpos J (Fin.last (k + n)) j q.1
  have elast : U (Fin.last (k + n)) = J (Fin.last (k + n)) := by simp [hI, outIntervals]
  simp only [fun j ↦ (hzJ j).1, fun j ↦ (hzJ j).2] at hwin hgap hlo hhi
  refine isWalledFold_of_inflected hi hv ?_ (u := (-M q.1 - b q.1.1 ax.castSucc) /
      a q.1.1 ax.castSucc) (v := (M q.1 - b q.1.1 ax.castSucc) / a q.1.1 ax.castSucc)
    (fun r hr j ↦ ?_) ?_ ?_ fun j ↦ ?_
  all_goals simp only [SaddlePath.member]
  · rw [(hzI _ _).1, (hzI _ _).2, elast]
    exact hwin
  · obtain rfl : r = ax := Fin.ext (by omega)
    have hrad : outRadius p N M r.castSucc q.1 = M q.1 := by
      have h' : ¬((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) := by omega
      simp [outRadius, outPiece, h', hr]
    obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := c) (J := J) hN hM hN₀ hM₀
      (Fin.castSucc_lt_last r).ne j q.1
    rw [(hzI _ _).1, (hzI _ _).2, hI, ea, eb, hrad]
    constructor <;> intro hside
    · change sideOf (c r.castSucc) (J r.castSucc) j = true at hside
      rw [if_pos hside]
    · change sideOf (c r.castSucc) (J r.castSucc) j = false at hside
      rw [hside, if_neg Bool.false_ne_true]
  · rw [(hzI _ _).1, elast]
    exact hlo
  · rw [(hzI _ _).2, elast]
    exact hhi
  · rw [(hzI _ _).1, (hzI _ _).2, elast]
    exact hgap j

variable {ι : Type*} [Fintype ι] {i : ℕ}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}

/-- **A move of framings over zoomed walls is placed** at all times. -/
theorem IsDualEnds.isPlanePlaced_zoom_out (h : IsDualEnds R₀ a₀ D) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, (Matrix.mulVec (R₀ a₀) y) a = y r)
    (hp : (p : ℕ) = i) {W : AxisWindow (ExtSimplex l)} {N₁ : ExtSimplex l → ℝ}
    (hfar : ∀ s, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR₀) W s (N₁ s))
    (hbound : ∀ s : ExtSimplex l, zoomFarBound (zoomBound (b s.1) (a s.1)) (N₁ s) ≤ N s)
    (haxis : ∀ s : ExtSimplex l,
      W.left s ≤ (-(M s + 1) - b s.1 ax.castSucc) / a s.1 ax.castSucc ∧
        (M s + 1 - b s.1 ax.castSucc) / a s.1 ax.castSucc ≤ W.right s)
    (hlast : ∀ s : ExtSimplex l,
      W.low s ≤ ((J (Fin.last (k + n))).a 0 s - b s.1 (Fin.last (k + n))) /
        a s.1 (Fin.last (k + n)) ∧
      ((J (Fin.last (k + n))).b (Fin.last _) s - b s.1 (Fin.last (k + n))) /
        a s.1 (Fin.last (k + n)) ≤ W.high s)
    (hfold : ∀ (s : ExtSimplex l) (τ : I), IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side
      ((h.saddlePath hax hn hR₀).member (s, τ)
        (fun r j ↦ (zoomIntervals hb ha hpos
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).a j s)
        fun r j ↦ (zoomIntervals hb ha hpos
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) r).b j s))
    {t : (Fin (l + 1) → ℝ) → ℝ} (ht : ContDiff ℝ ∞ t)
    (htI : ∀ s : ExtSimplex l, t s.1 ∈ Icc (0 : ℝ) 1) :
    IsPlanePlaced (D.fieldsAt t R₀ a₀).frame.centre (D.fieldsAt t R₀ a₀).frame.plane
      ((D.fieldsAt t R₀ a₀).frame.timedHeight ax fun _ ↦ 0)
      (zoomIntervals hb ha hpos (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1)) := by
  refine h.isPlanePlaced_of_walled hax hn hR₀ (p := p) ht htI _ fun s ↦ ?_
  obtain ⟨B, hB, -, -⟩ := (hfar s).isWalled_zoom_outPlaces hN hM hN₀ hM₀ hb ha hpos
    (h.isSaddle_saddlePath hax hn hR₀ hp) (hbound s)
    (fun r hr ↦ by
      obtain rfl : r = ax := Fin.ext (by omega)
      exact haxis s) (hlast s) ⟨t s.1, htI s⟩
  exact ⟨_, B, hB, hfold s _⟩

end TangleGeneral.Higher
