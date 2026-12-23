import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InCorners
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomBeyond

/-!
# Walls at the corners of walls in from far numbers

Let a path of straight members have its profiles beyond the windows over zoomed walls out, whose
number is far enough for it, and at a time be between walls over given intervals within the window
of the path.  Where the numbers exceed the bound of the ends of these intervals times that of the
zoom, the members at that time are between walls at the corners of walls in from the zoomed walls
to the given intervals, with intervals on both sides.

## Main results

* `TangleGeneral.Higher.isWalledIn_zoom_out`: **walls at the corners from far numbers.**
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {T : Type} [TopologicalSpace T] {kk : Fin (k + (n + 1)) → ℕ}
  {p : Fin (n + 1)} {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ}
  {J J₁ : ∀ a, IntSimplex (kk a) l} {N M : ExtSimplex l → ℝ}
  {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}

/-- **Walls at the corners of walls in** to intervals over which the members at the time are
between walls, from zoomed walls out with far numbers. -/
theorem isWalledIn_zoom_out {sgn : ℝ} {Q : SaddlePath k n (ExtSimplex l) T}
    (hQ : Q.IsSaddle p sgn) (τ : T) (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
    (hN₀ : ∀ t, 0 ≤ N t) (hM₀ : ∀ t, 0 ≤ M t) (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ w r, 0 < a w r) {W : AxisWindow (ExtSimplex l)} {N₁ : ExtSimplex l → ℝ}
    (hfar : ∀ t, IsFar p sgn Q W t (N₁ t))
    (hbound : ∀ t, zoomFarBound (zoomBound (b t.1) (a t.1)) (N₁ t) ≤ N t)
    (haxis : ∀ t (r : Fin (k + n)), (r : ℕ) + 1 = k + n →
      W.left t ≤ (-(M t + 1) - b t.1 r.castSucc) / a t.1 r.castSucc ∧
        (M t + 1 - b t.1 r.castSucc) / a t.1 r.castSucc ≤ W.right t)
    (hlow : ∀ t, W.low t ≤ (zoomIntervals hb ha hpos J (Fin.last (k + n))).a 0 t ∧
      W.low t ≤ (J₁ (Fin.last (k + n))).a 0 t)
    (hhigh : ∀ t, (zoomIntervals hb ha hpos J (Fin.last (k + n))).b (Fin.last _) t ≤ W.high t ∧
      (J₁ (Fin.last (k + n))).b (Fin.last _) t ≤ W.high t)
    (hreach : ∀ t, zoomBound (b t.1) (a t.1) * (boxReach J₁ t + 1) ≤ N t ∧
      zoomBound (b t.1) (a t.1) * (boxReach J₁ t + 1) ≤ M t)
    (hfold : ∀ t, IsWalledFold (fun i ↦ sideOf (c i) (J i)) (Q.member (t, τ)
      (fun i j ↦ (zoomIntervals hb ha hpos
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) i).a j t)
      fun i j ↦ (zoomIntervals hb ha hpos
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) i).b j t))
    (hend : ∀ t, ∃ B₀ : WallBudget,
      let E := Q.member (t, τ) (fun i j ↦ (J₁ i).a j t) (fun i j ↦ (J₁ i).b j t)
      IsWalled p (fun i ↦ sideOf (c i) (J i)) B₀ E ∧
        IsWalledFold (fun i ↦ sideOf (c i) (J i)) E ∧ W.left t ≤ B₀.left ∧ B₀.right ≤ W.right t)
    (hends : ∀ i, sideOf (c i) (J i) 0 = false ∧ sideOf (c i) (J i) (Fin.last _) = true) :
    IsWalledIn p Q τ (fun i ↦ sideOf (c i) (J i))
      (zoomIntervals hb ha hpos (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1))
      J₁ := by
  refine ⟨hends, fun t ↦ ?_⟩
  obtain ⟨B, hwide, hl, hr⟩ := (hfar t).isWalled_zoom_window hN hM hN₀ hM₀ hb ha hpos (c := c)
    (J := J) hQ (hbound t) (haxis t) τ
  obtain ⟨B₀, hB₀, hF₀, hl₀, hr₀⟩ := hend t
  have hbe := fun i hi j ↦ zoom_outPlaces_beyond (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hb ha
    hpos (i := i) (hreach t).1 (hreach t).2 hi j
  have elast : outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) (Fin.last (k + n)) =
      J (Fin.last (k + n)) := by simp [outIntervals]
  have zl : ∀ j, (zoomIntervals hb ha hpos (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J
      fun _ ↦ 1) (Fin.last (k + n))).a j t =
        (zoomIntervals hb ha hpos J (Fin.last (k + n))).a j t ∧
      (zoomIntervals hb ha hpos (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J
      fun _ ↦ 1) (Fin.last (k + n))).b j t =
        (zoomIntervals hb ha hpos J (Fin.last (k + n))).b j t := fun j ↦ by
    obtain ⟨e₁, e₂⟩ := zoomIntervals_eq hb ha hpos (outIntervals p
      (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) (Fin.last (k + n)) j t
    obtain ⟨e₁', e₂'⟩ := zoomIntervals_eq hb ha hpos J (Fin.last (k + n)) j t
    rw [e₁, e₂, e₁', e₂', elast]
    exact ⟨rfl, rfl⟩
  obtain ⟨hf, hmid, hend', ho⟩ := exists_wallsIn_corners
    (M := Q.member (t, τ) (fun i j ↦ (J₁ i).a j t) fun i j ↦ (J₁ i).b j t) (J₁ := J₁) hwide
    (fun i hi ↦ update_of_ne hi _ _) (fun i hi ↦ update_of_ne hi _ _) (by
      rintro _ (rfl | rfl) <;> simp only [update_self]
      · exact ⟨(hlow t).1.trans_eq (zl 0).1.symm, (zl _).2.trans_le (hhigh t).1⟩
      · exact ⟨(hlow t).2, (hhigh t).2⟩) (hfold t) hB₀ hF₀
    (fun i _ ↦ hends i) (fun i j hi ↦ (hbe i hi j).1) fun i j hi ↦ (hbe i hi j).2
  exact ⟨B₀, B, hf, hmid, hend', ho, hl.trans_le hl₀, hr₀.trans_eq hr.symm⟩

end TangleGeneral.Higher
