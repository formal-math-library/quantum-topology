import Canon.TangleGeneral.Higher.Proofs.Members
import Canon.TangleGeneral.Higher.Proofs.SheetFamily

/-!
# The tangles of the members

The data of a member are a framed family of sheets, framed by the sheared turns. Its tangles are
defined where the horizontal coordinates miss the intervals and the critical values of the height
miss those of the last time.

## Main definitions

* `TangleGeneral.Higher.Member.sheet`: the sheets of a member.

## Main results

* `TangleGeneral.Higher.Member.isPlaced_sheet`: when the sheets are placed.
* `TangleGeneral.Higher.Member.frame_sheet_of_slope_eq_zero`: the framing at horizontal points.
* `TangleGeneral.Higher.Member.tangle_spatial`: naturality in the simplex.
-/

open HigherBord HigherTangle ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} (M : Member k n l) {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **The framed sheets of a member.** -/
def sheet : Higher.Sheet k (n + 1) l where
  path := M.point
  coord p := M.along p.2 (horizontal k n p.1)
  frame q := M.lineAt (q.1.1, q.1.2, q.2)
  smooth_path := M.smooth_point
  continuous_coord :=
    (M.continuous_along.comp continuous_snd).clm_apply
      ((horizontal k n).continuous.comp continuous_fst)
  coord_path := M.along_point
  continuous_frame := M.continuous_lineAt.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  frame_injective _ := M.injective_lineAt _
  frame_zero τ s v := DFunLike.congr_fun (M.lineAt_zero τ s) v
  frame_one q v i := by simp [M.lineAt_one, lastFrame]

/-- The horizontal coordinates of the sheets. -/
theorem sheet_path_castSucc (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) (i : Fin (k + n)) :
    M.sheet.path q i.castSucc = M.dir q.2 q.1 i :=
  congrFun (M.horizontal_point q) i

/-- The last coordinate of the sheets is the height. -/
theorem sheet_path_last (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    M.sheet.path q (Fin.last (k + n)) = M.height q := by
  simp [sheet, point, horizontalIncl, lastUnit]

/-- **At horizontal points the framing is the turn.** -/
theorem frame_sheet_of_slope_eq_zero {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : M.slope (τ, s.1) = 0) (t : unitInterval) : M.sheet.frame ((τ, s), t) = M.turn (s, t) :=
  M.lineAt_of_slope_eq_zero h t

/-- **When the sheets are placed**: in the boxes the horizontal coordinates avoid the intervals
and the critical values of the height avoid those of the last time. -/
theorem isPlaced_sheet
    (havoid : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l),
      (M.sheet.path (τ, s.1), s) ∈ boxFamily I → ∀ i : Fin (k + n), ∀ j,
        M.dir s.1 τ i < (I i.castSucc).a j s ∨ (I i.castSucc).b j s < M.dir s.1 τ i)
    (hcrit : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l),
      (M.sheet.path (τ, s.1), s) ∈ boxFamily I → M.slope (τ, s.1) = 0 → ∀ j,
        M.height (τ, s.1) < (I (Fin.last (k + n))).a j s ∨
          (I (Fin.last (k + n))).b j s < M.height (τ, s.1)) :
    M.sheet.IsPlaced I := by
  intro τ s hbox i j h h'
  induction i using Fin.lastCases with
  | cast i =>
    rw [sheet_path_castSucc] at h h'
    rcases havoid τ s hbox i j with e | e <;> linarith
  | last =>
    replace h : (I (Fin.last (k + n))).a j s ≤ M.height (τ, s.1) := M.sheet_path_last _ ▸ h
    replace h' : M.height (τ, s.1) ≤ (I (Fin.last (k + n))).b j s := M.sheet_path_last _ ▸ h'
    have hne : M.slope (τ, s.1) ≠ 0 := fun e => by
      rcases hcrit τ s hbox e j with e' | e' <;> linarith
    obtain ⟨v, hv⟩ : ∃ v, M.slope (τ, s.1) v ≠ 0 := by
      by_contra hc
      exact hne (ContinuousLinearMap.ext fun v => by simpa using not_exists.1 hc v)
    intro w
    refine ⟨(w ⟨_, le_rfl⟩ / M.slope (τ, s.1) v) • v, funext fun ⟨r, hr⟩ => ?_⟩
    obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
    show (fderiv ℝ M.point (τ, s.1)).comp (ContinuousLinearMap.inl ℝ _ _) _ _ = _
    rw [fderiv_point_inl]
    have hc : ∀ c : ℝ, M.slope (τ, s.1) (c • v) = c * M.slope (τ, s.1) v := fun c => by simp
    simp [horizontalIncl, lastUnit]
    exact (hc _).trans (div_mul_cancel₀ _ hv)

/-- **The tangles of members commute with maps of vertices.** -/
theorem tangle_spatial (hI : M.sheet.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (hI' : (M.spatial f).sheet.IsPlaced fun i => (I i).spatial f) :
    (M.sheet.tangle hI).spatial f = (M.spatial f).sheet.tangle hI' := by
  rw [Higher.Sheet.tangle_spatial]
  exact Higher.Sheet.tangle_congr (M.sheet.spatial f) (C' := (M.spatial f).sheet)
    (fun _ _ => rfl) (funext fun q => (M.lineAt_spatial f (q.1.1, q.1.2, q.2)).symm) _ _

end TangleGeneral.Higher.Member
