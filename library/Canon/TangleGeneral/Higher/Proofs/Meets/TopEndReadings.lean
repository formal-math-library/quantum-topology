import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# The readings of the marks at the end at the top axis

On the lifts of the planes along their slopes the marks at the end over fields at the end have the
product of the fields grown along the axis and read their rows by their covectors, without weights.
These are the readings asked for the data along the axes at the end of a straight move.

## Main results

* `TangleGeneral.Higher.IsTopEndFields.topEndMark_readings`: **the readings.**
-/

open Matrix HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
  {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (l + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
  {δ : (Fin (l + 1) → ℝ) → ℝ}

/-- **The readings of the mark at the end**: the product and rows of the fields at the end, when
the product of the mark is that of the fields, and no weights. -/
theorem IsTopEndFields.topEndMark_readings (h : IsTopEndFields g F D L δ) (hone : ∃ i, g i = 1)
    (b : Bool) (s : ExtSimplex l) {ax : Fin (k + (n + 1))} (hax : ax = Fin.last (k + n))
    {a : ℝ} {w : Mark k (n + 1)} (hw : w.2.2 = 0)
    (hq : ∀ x y, F.plane s.1 x = x → F.plane s.1 y = y →
      weightedDot w.2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ y) = x ⬝ᵥ F.product s.1 *ᵥ y) :
    let μ := topEndMark (topEndVelocity b (D s.1) (L s.1) (δ s.1) (F.axis s.1) a)
      ((F.withEndFraming b D L δ).rows s.1) w
    (∀ x y, F.plane s.1 x = x → F.plane s.1 y = y →
      weightedDot μ.2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ y) =
        x ⬝ᵥ (F.withEndFraming b D L δ).product s.1 *ᵥ y) ∧
    (∀ c x, μ.1 c ⬝ᵥ (slopeLift ax a *ᵥ x) =
      ((F.withEndFraming b D L δ).rows s.1 *ᵥ x) c) ∧
    μ.2.2 = 0 := by
  intro μ
  obtain ⟨hinj, hplane, haxis, -⟩ := h.topEndVelocity_spec hone b s.1 a hw
  have hT := h.isTopFields hone b
  refine ⟨fun x y hx hy ↦ hT.weightedDot_topEndMark hinj hplane hax
    (topEndVelocity_eq_slopeLift _ _ _ _ _ hax a) haxis
    (fun _ _ ⟨z, hz⟩ ⟨z', hz'⟩ ↦ hq _ _ (hz ▸ hT.plane_framing s z) (hz' ▸ hT.plane_framing s z'))
    rfl (hT.exists_framing_eq s hx) (hT.exists_framing_eq s hy), fun c x ↦ ?_, hw⟩
  show horizontalIncl k (n + 1) _ ⬝ᵥ _ = _
  rw [horizontalIncl_dotProduct, slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl,
    horizontal_lastUnit, smul_zero, add_zero]
  rfl

end TangleGeneral.Higher
