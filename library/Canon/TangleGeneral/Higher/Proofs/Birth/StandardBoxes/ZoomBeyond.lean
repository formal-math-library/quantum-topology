import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallNumbers
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomPlaced

/-!
# Zoomed walls beyond given intervals

Walls out far enough for a zoom are between walls after it also over any wider window of the last
time, and are beyond given intervals on their sides when their numbers exceed a bound of the ends
of these times that of the zoom.

## Main results

* `TangleGeneral.Higher.IsFar.isWalled_zoom_window`: **over the whole window of the last time.**
* `TangleGeneral.Higher.zoom_outPlaces_beyond`: **beyond given intervals.**
* `TangleGeneral.Higher.Avoids.sideOf_ends`: intervals around a point are on both sides of it.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- **Intervals around a point which they avoid are on both sides of it.** -/
theorem Avoids.sideOf_ends {K l : ℕ} {c : ExtSimplex l → ℝ} {I : IntSimplex K l} (h : Avoids c I)
    (hc : Continuous c) {s : ExtSimplex l} (hs : c s ∈ Ioo (I.a 0 s) (I.b (Fin.last _) s)) :
    sideOf c I 0 = false ∧ sideOf c I (Fin.last _) = true :=
  ⟨Bool.eq_false_iff.2 fun e ↦ ((h.sideOf_spec hc s 0).1 e).not_gt hs.1,
    Bool.of_not_eq_false fun e ↦ ((h.sideOf_spec hc s (Fin.last _)).2 e).not_gt hs.2⟩

variable {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
  (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s)
  {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a)
  (hpos : ∀ w r, 0 < a w r)

/-- **The members are walled over the window of the last time** and zoomed walls, when the number
of the walls is beyond what they ask and the window holds the zoomed walls of the axis. -/
theorem IsFar.isWalled_zoom_window {T : Type} [TopologicalSpace T] {sgn : ℝ}
    {Q : SaddlePath k n (ExtSimplex l) T} {W : AxisWindow (ExtSimplex l)} (hQ : Q.IsSaddle p sgn)
    {s : ExtSimplex l} {N₁ : ℝ} (hfar : IsFar p sgn Q W s N₁)
    (hbound : zoomFarBound (zoomBound (b s.1) (a s.1)) N₁ ≤ N s)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left s ≤ (-(M s + 1) - b s.1 r.castSucc) / a s.1 r.castSucc ∧
        (M s + 1 - b s.1 r.castSucc) / a s.1 r.castSucc ≤ W.right s) (τ : T) :
    let Z := zoomIntervals hb ha hpos
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1)
    ∃ B, IsWalled p (fun i ↦ sideOf (c i) (J i)) B (Q.member (s, τ)
        (update (fun r j ↦ (Z r).a j s) (Fin.last (k + n)) fun _ ↦ W.low s)
        (update (fun r j ↦ (Z r).b j s) (Fin.last (k + n)) fun _ ↦ W.high s)) ∧
      B.left = W.left s ∧ B.right = W.right s := by
  intro Z
  set U := outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1
  have hz := fun r j ↦ zoomIntervals_eq hb ha hpos U r j s
  have hb' := fun r j ↦ outPlaces_bounds (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hQ.pos r j s
  have he : ∀ r : Fin (k + n), r.castSucc ≠ Fin.last (k + n) := fun r ↦
    (Fin.castSucc_lt_last r).ne
  refine hfar.exists_isWalled_zoom hQ τ (hpos s.1)
    (update (fun r j ↦ (U r).a j s) (Fin.last (k + n))
      fun _ ↦ a s.1 (Fin.last (k + n)) * W.low s + b s.1 (Fin.last (k + n)))
    (update (fun r j ↦ (U r).b j s) (Fin.last (k + n))
      fun _ ↦ a s.1 (Fin.last (k + n)) * W.high s + b s.1 (Fin.last (k + n)))
    _ _ hbound (fun r j ↦ ?_) (fun r j ↦ ?_) (fun r hr ↦ ?_) (by simp) (fun r hr ↦ ?_)
    fun r hr j ↦ ?_
  iterate 2
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
    · simp only [update_self]
      field_simp [(hpos s.1 (Fin.last (k + n))).ne']
      ring
    · simp only [update_of_ne hr]
      first | exact (hz r j).1 | exact (hz r j).2
  · simp only [update_of_ne (he r)]
    rw [(hz _ _).1, (hz _ _).2]
    exact ⟨(haxis r hr).1.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right ((hb' r 0).1 hr).1 _) (hpos _ _).le),
      (div_le_div_of_nonneg_right (sub_le_sub_right ((hb' r _).1 hr).2 _) (hpos _ _).le).trans
        (haxis r hr).2⟩
  · simp only [update_of_ne (he r)]
    exact ⟨⟨((hb' r 0).2.1 hr).1, ((hb' r _).2.1 hr).2.1⟩, fun j ↦ ((hb' r j).2.1 hr).2.2⟩
  · simp only [update_of_ne (he r)]
    exact (hb' r j).2.2 hr

/-- **Zoomed walls are beyond given intervals** on their sides, when their numbers exceed a bound
of the ends of these times that of the zoom. -/
theorem zoom_outPlaces_beyond {J₁ : ∀ a, IntSimplex (kk a) l} {s : ExtSimplex l}
    (hNs : zoomBound (b s.1) (a s.1) * (boxReach J₁ s + 1) ≤ N s)
    (hMs : zoomBound (b s.1) (a s.1) * (boxReach J₁ s + 1) ≤ M s) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) (j : Fin (kk i + 1)) :
    let Z := zoomIntervals hb ha hpos
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1)
    (sideOf (c i) (J i) j = true → (J₁ i).b j s ≤ (Z i).a j s) ∧
      (sideOf (c i) (J i) j = false → (Z i).b j s ≤ (J₁ i).a j s) := by
  intro Z
  obtain ⟨hΛ, hb', ha', -⟩ := zoomBound_spec (b s.1) (a s.1) i
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb'
  obtain ⟨hR, hR₁, hR₂⟩ := boxReach_spec J₁ i s
  have h₁ : a s.1 i * boxReach J₁ s + zoomBound (b s.1) (a s.1) ≤
      zoomBound (b s.1) (a s.1) * (boxReach J₁ s + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha' (zero_le_one.trans hR)]
  have hone : 1 ≤ N s := by nlinarith
  have hrad : zoomBound (b s.1) (a s.1) * (boxReach J₁ s + 1) ≤ outRadius p N M i s := by
    unfold outRadius
    split_ifs
    exacts [hNs.trans (le_mul_of_one_le_left (hN₀ s) hone), hNs, hMs]
  obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hi j s
  obtain ⟨za, zb⟩ := zoomIntervals_eq hb ha hpos
    (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) i j s
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · refine (((J₁ i).b_mono j _ (Fin.le_last j) s).trans hR₂).trans ?_
    rw [za, ea, if_pos hj, le_div_iff₀ (hpos _ _)]
    linarith
  · refine le_trans ?_ (hR₁.trans ((J₁ i).a_mono 0 j (Fin.zero_le j) s))
    rw [zb, eb, hj, if_neg Bool.false_ne_true, div_le_iff₀ (hpos _ _)]
    linarith

end TangleGeneral.Higher
