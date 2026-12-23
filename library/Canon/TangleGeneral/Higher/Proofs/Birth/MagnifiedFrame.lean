import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData

/-!
# Frames of straight moves with magnified forms

Frames whose forms and weights are times one positive smooth function of the parameter are frames
of straight moves again, with all the forms on the way times this function.  So the frame of a
member whose form across the axis was magnified has the slopes, rows and axis of the one before,
and the second derivatives allowed for that one are allowed times the magnification.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.magnify`: **the magnified frame.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.magnify`: **it is that of a straight move.**
* `TangleGeneral.Higher.StraightFrame.formAt_magnify`: its forms on the way.
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ}

namespace StraightFrame

/-- **The frame with its form and weight magnified** by a function of the parameter. -/
def magnify (F : StraightFrame k n i l) (μ : (Fin (l + 1) → ℝ) → ℝ) : StraightFrame k n i l :=
  { F with
    form := fun u ↦ μ u • F.form u
    weight := fun u ↦ μ u * F.weight u }

/-- **Its forms on the way are magnified.** -/
theorem formAt_magnify (F : StraightFrame k n i l) (μ : (Fin (l + 1) → ℝ) → ℝ) (τ : ℝ)
    (u : Fin (l + 1) → ℝ) : (F.magnify μ).formAt τ u = μ u • F.formAt τ u :=
  formAt_of_smul (F := F) (F₁ := F.magnify μ) rfl rfl rfl rfl rfl τ

/-- It depends at each parameter on the fields and the function there alone. -/
theorem magnify_fixed_congr {F : StraightFrame k n i l} {F' : StraightFrame k n i m}
    {μ : (Fin (l + 1) → ℝ) → ℝ} {μ' : (Fin (m + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    {u' : Fin (m + 1) → ℝ} (hF : F.fixed u = F'.fixed u') (hμ : μ u = μ' u') :
    (F.magnify μ).fixed u = (F'.magnify μ').fixed u' := by
  rw [show (F.magnify μ).fixed u = (F.fixed u).magnify fun _ ↦ μ u from rfl,
    show (F'.magnify μ').fixed u' = (F'.fixed u').magnify fun _ ↦ μ' u' from rfl, hF, hμ]

end StraightFrame

/-- **A frame magnified by a positive smooth function is that of a straight move.** -/
theorem IsStraightFrame.magnify {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {μ : (Fin (l + 1) → ℝ) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ u, 0 < μ u) : IsStraightFrame R (F.magnify μ) :=
  { h with
    contDiff_form := fun a b ↦ hμ.mul (h.contDiff_form a b)
    contDiff_weight := hμ.mul h.contDiff_weight
    isAligned := fun u ↦ (h.isAligned u).smul (hpos u)
    isSlopeForm := fun u a ↦ (h.isSlopeForm u a).smul (hpos u)
    weight_pos := fun u ↦ mul_pos (hpos u) (h.weight_pos u) }

end TangleGeneral.Higher
