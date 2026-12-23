import Canon.TangleGeneral.Generation.Proofs.Arc.SlotCentre
import Canon.TangleGeneral.Generation.Proofs.Arc.Smooth

/-!
# The side of the extrema of the new families

The centres of a new family of the step to the minima are nondegenerate minima and those of the
step to the maxima nondegenerate maxima, so along every parameter at a centre the second
derivative of the height has the sign of the side to which the member runs.

## Main results

* `TangleGeneral.Generation.sideSign_mul_heightDeriv_pos_minimum`: the new families with a
  minimum run upwards.
* `TangleGeneral.Generation.sideSign_mul_heightDeriv_pos_maximum`: those with a maximum downwards.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **The centres of the new families of the step to the minima are minima.** -/
theorem sideSign_mul_heightDeriv_pos_minimum
    (z : (newPart (isCentredStep_oneMinimum k).mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) (γ : ℝ → Fin (k + 1) → ℝ)
    (hγ : IsCurveAt (MarkedSimplex.toTangSimplex z.1).M
      ((0 : Fin 0 → ℝ), (isCentredStep_oneMinimum k).centre z s, s) γ) :
    0 < sideSign true * heightDeriv γ 2 := by
  obtain ⟨hx, hh, -⟩ := (isCentredStep_oneMinimum k).isNewPoint_centre z s
  have hmin : IsMinimum (MarkedSimplex.toTangSimplex z.1).M _ := z.2.1.1 _ hx hh
  simpa [sideSign] using hmin.pos (MarkedSimplex.toTangSimplex z.1).toPBordSimplex hx hγ

/-- **The centres of the new families of the step to the maxima are maxima.** -/
theorem sideSign_mul_heightDeriv_pos_maximum
    (z : (newPart (isCentredStep_oneMaximum k).mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) (γ : ℝ → Fin (k + 1) → ℝ)
    (hγ : IsCurveAt (MarkedSimplex.toTangSimplex z.1).M
      ((0 : Fin 0 → ℝ), (isCentredStep_oneMaximum k).centre z s, s) γ) :
    0 < sideSign false * heightDeriv γ 2 := by
  obtain ⟨hx, hh, hn⟩ := (isCentredStep_oneMaximum k).isNewPoint_centre z s
  have hmax := (z.2.1.1 _ hx hh).resolve_left hn
  simpa [sideSign] using (hmax.neg (MarkedSimplex.toTangSimplex z.1).toPBordSimplex hx hγ).1

end TangleGeneral.Generation
