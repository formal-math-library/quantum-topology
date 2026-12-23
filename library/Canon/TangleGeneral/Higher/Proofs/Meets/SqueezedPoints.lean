import Canon.TangleGeneral.Higher.Proofs.Meets.Placed

/-!
# Critical points of births over squeezed planes in the boxes

On intervals of a pair a critical point of a birth over a squeezed plane lies in the box as the
point of the graph of the profile over its abscissa does.  So members over squeezed and over flat
planes with one height have the same horizontal points in the boxes.

## Main results

* `TangleGeneral.Higher.Member.IsSqueezedBirth.mem_boxFamily_iff_graphInBox`: **the graph decides.**
* `TangleGeneral.Higher.Member.IsSqueezedBirth.mem_boxFamily_iff`: **the flat member decides.**
-/

open Set HigherBord
open TangleGeneral.Generation (GraphInBox)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {p : Fin (n + 2)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {M : Member k (n + 1) l} {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
  {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}

/-- **A critical point lies in the box as the graph of the profile does.** -/
theorem IsSqueezedBirth.mem_boxFamily_iff_graphInBox (h : M.IsSqueezedBirth p μ D)
    (hμ : ContDiff ℝ ∞ μ) (hI : IsPairPlaced I μ) (hs : M.slope (τ, s.1) = 0) :
    (M.sheet.path (τ, s.1), s) ∈ boxFamily I ↔
      GraphInBox (m := k + n) I s (D s τ (Fin.last (k + n)))
        (μ (D s τ (Fin.last (k + n)), s.1)) := by
  refine ⟨fun hbox ↦ h.graphInBox_of_slope_eq_zero hμ hI hbox hs, fun hg ↦ ?_⟩
  obtain ⟨hz, -⟩ := (h.slope_eq_zero_iff hμ τ s).1 hs
  have hX : |D s τ (Fin.last (k + n))| ≤ 4 := abs_le.2
    ⟨(hI.within_last 0 0 s).1.1.trans hg.2.1.1.le, hg.2.1.2.le.trans (hI.within_last _ 0 s).1.2⟩
  have hoffz : ∀ r, ¬ IsRow p r → D s τ r = 0 := fun r hr ↦
    hz r fun e ↦ hr (by rw [e]; exact isRow_last p)
  have hrow : ∀ r, IsRow p r → r ≠ Fin.last (k + n) → |M.dir s.1 τ r| < 8 := fun r hr hne ↦
    h.small_rows s τ hoffz hX (fun a _ ha ↦ by rw [hz a ha, abs_zero]; norm_num) r hr hne
  have hsmall : ∀ r, r ≠ Fin.last (k + n) → |M.dir s.1 τ r| < 8 := fun r hne ↦ by
    by_cases hr : IsRow p r
    · exact hrow r hr hne
    · refine h.small_off s τ hX (fun a ha ↦ ?_) ?_ r hr
      · by_cases hl : a = Fin.last (k + n)
        · rw [hl, h.axis]
          linarith
        · linarith [hrow a ha hl]
      · rw [Finset.sum_eq_zero fun a _ ↦ by
          split_ifs with ha
          · rfl
          · rw [hoffz a ha]; ring]
        exact add_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity)
  intro i
  induction i using Fin.lastCases with
  | last =>
    have e : M.sheet.path (τ, s.1) (Fin.last (k + (n + 1))) =
        μ (D s τ (Fin.last (k + n)), s.1) := (M.sheet_path_last _).trans (h.height_of_axis hz)
    exact ⟨hg.2.2.1.trans_eq e.symm, e.trans_lt hg.2.2.2⟩
  | cast r =>
    show (I _).a 0 s < M.sheet.path (τ, s.1) _ ∧ M.sheet.path (τ, s.1) _ < _
    rw [M.sheet_path_castSucc]
    by_cases hne : r = Fin.last (k + n)
    · subst hne
      rw [h.axis]
      exact hg.2.1
    · have hlt : (r.castSucc : ℕ) < k + n := Fin.val_lt_last hne
      obtain ⟨h₁, h₂⟩ := hg.1 _ hlt
      obtain ⟨e₁, e₂⟩ := abs_lt.1 (hsmall r hne)
      constructor
      · rcases hI.outside r.castSucc hlt 0 s with e | e
        · linarith [(I r.castSucc).lt 0 s]
        · linarith
      · rcases hI.outside r.castSucc hlt (Fin.last _) s with e | e
        · linarith
        · linarith [(I r.castSucc).lt (Fin.last _) s]

/-- **A member over squeezed planes and the flat one of the same height have the same horizontal
points in the box.** -/
theorem IsSqueezedBirth.mem_boxFamily_iff {M' : Member k (n + 1) l} (hM : M.IsFlatBirth p μ)
    (h : M'.IsSqueezedBirth p μ fun s ↦ M.dir s.1) (hμ : ContDiff ℝ ∞ μ) (hI : IsPairPlaced I μ)
    (hs' : M'.slope (τ, s.1) = 0) :
    (M'.sheet.path (τ, s.1), s) ∈ boxFamily I ↔ (M.sheet.path (τ, s.1), s) ∈ boxFamily I := by
  obtain ⟨hz, -⟩ := (h.slope_eq_zero_iff hμ τ s).1 hs'
  rw [h.mem_boxFamily_iff_graphInBox hμ hI hs']
  refine ⟨fun hg i ↦ ?_, fun hb ↦ ⟨fun i hi ↦ ?_, ?_, ?_⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      have e : M.sheet.path (τ, s.1) (Fin.last (k + (n + 1))) =
          μ (M.dir s.1 τ (Fin.last (k + n)), s.1) :=
        (M.sheet_path_last _).trans
          (((hM.height_eq τ s).trans (h.height_eq τ s).symm).trans (h.height_of_axis hz))
      exact ⟨hg.2.2.1.trans_eq e.symm, e.trans_lt hg.2.2.2⟩
    | cast r =>
      show (I _).a 0 s < M.sheet.path (τ, s.1) _ ∧ M.sheet.path (τ, s.1) _ < _
      rw [M.sheet_path_castSucc]
      by_cases hne : r = Fin.last (k + n)
      · subst hne
        exact hg.2.1
      · rw [hz r hne]
        exact hg.1 _ (Fin.val_lt_last hne)
  · obtain ⟨r, rfl⟩ : ∃ r : Fin (k + (n + 1)), r.castSucc = i :=
      Fin.exists_castSucc_eq.2 fun e ↦ by rw [e] at hi; simp at hi
    have e := hb r.castSucc
    dsimp only at e
    rwa [M.sheet_path_castSucc, hz r fun e' ↦ by simp [e'] at hi] at e
  · have e := hb (Fin.last (k + n)).castSucc
    dsimp only at e
    rwa [M.sheet_path_castSucc] at e
  · have e := hb (Fin.last (k + (n + 1)))
    dsimp only at e
    rwa [M.sheet_path_last, hM.height_eq, ← h.height_eq, h.height_of_axis hz] at e

end TangleGeneral.Higher.Member
