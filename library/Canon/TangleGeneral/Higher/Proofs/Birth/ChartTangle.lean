import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.SheetPatch

/-!
# Tangles covered by birth charts

A birth chart of a family which agrees with a set on an open set of positions and parameters,
with coordinates continuous on the points, is a patch of sheets of that set.  So a set in the
boxes which is proper over their compact parts, is near each of its points the set of a birth
chart and is submersive over the intervals gives a family of bordisms, through the bordisms of
sets with patches.

## Main results

* `TangleGeneral.Higher.IsBirthChart.isSheetPatch`: birth charts are patches of sheets.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.IsBirthChart

variable {k n l : ℕ} {p : Fin (n + 1)} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- The differential of the sheets along the coordinates at a fixed parameter. -/
theorem fderiv_slice (h : IsBirthChart p M dom φ F sh)
    {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun x ↦ φ (x, q.2)) q.1 v = fderiv ℝ φ q (v, 0) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ q) (q.1, q.2) :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun x ↦ φ (x, q.2))
      ((fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ _ _)) q.1 :=
    HasFDerivAt.comp (g := φ) q.1 hd (hasFDerivAt_prodMk_left q.1 q.2)
  rw [hc.fderiv]
  rfl

/-- **A birth chart is a patch of sheets** of every set with the same points over an open set,
once its coordinates are continuous on them. -/
theorem isSheetPatch (h : IsBirthChart p M dom φ F sh) {S : Set (Total 0 (k + (n + 1)) l)}
    {W : Set (Ambient 0 (k + (n + 1)) l)} (hW : IsOpen W)
    (hS : ∀ x : Total 0 (k + (n + 1)) l, x.toAmbient ∈ W → (x ∈ S ↔ x ∈ M))
    {coord : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → Fin (n + 1) → ℝ}
    (hcoord : ∀ τ (s : ExtSimplex l), (τ, s.1) ∈ dom →
      ((0 : Fin 0 → ℝ), φ (τ, s.1), s.1) ∈ W → coord (φ (τ, s.1), s) = τ)
    (hcont : ContinuousOn coord {q | ((0 : Fin 0 → ℝ), q.1, q.2.1) ∈ W ∧
      ∃ τ, (τ, q.2.1) ∈ dom ∧ q.1 = φ (τ, q.2.1)}) :
    IsSheetPatch S W dom φ coord where
  isOpen := hW
  isOpen_dom := h.isOpen
  contDiffOn := h.contDiffOn
  injective_velocity τ s hτ _ v w e := h.injective_fderiv _ hτ (by
    simpa only [h.fderiv_slice hτ] using e)
  mem_iff x hx := by
    obtain ⟨z, y, s⟩ := x
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [hS _ hx, h.mem_iff]
    exact exists_congr fun τ ↦ and_congr_right fun _ ↦ eq_comm
  coord_path := hcoord
  continuousOn_coord := hcont

end TangleGeneral.Higher.IsBirthChart
