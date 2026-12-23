import Canon.TangleGeneral.Higher.Proofs.Birth.LegChoices
import Canon.TangleGeneral.Higher.Proofs.Birth.NaturalMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.PathNatural
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStar

/-!
# The weight chosen before a move of framings

The moves after a straight move ask for weights above margins closed upwards, and raising keeps
the class only upwards from the weight at the end.  So one weight is chosen for all simplices at
once: smooth, natural, above that weight and one above a value which the margins allow.

## Main definitions

* `TangleGeneral.Higher.raisedWeight R hR f`: **the weight**, above `f` and in the margins `R`.

## Main results

* `TangleGeneral.Higher.raisedWeight_spec`: **what it gives.**
* `TangleGeneral.Higher.raisedWeight_map`: it is natural.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

section Weight

variable {X : SSet.{0}} (R : SmoothMargins X ℝ)
  (hR : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), IsUpperSet {Λ | R.Allows x s Λ})
  (f : NaturalFunction X)

/-- The margins with the values above the function and zero. -/
def raisedWeightMargins : SmoothMargins X ℝ :=
  R.andAbove (aboveMargins (NaturalFunction.map₂ (fun a _ ↦ max a 0)
    (by fun_prop) f f)) hR fun _ x s ↦ isUpperSet_aboveMargins _ x s

/-- **The weight**: one more than the chosen value, read at all vectors. -/
def raisedWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) (u : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  1 + pointValue ((raisedWeightMargins R hR f).choice x) u

/-- It is smooth. -/
theorem contDiff_raisedWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    ContDiff ℝ ∞ (raisedWeight R hR f x) :=
  contDiff_const.add (contDiff_pointValue ((raisedWeightMargins R hR f).isSmooth_choice x))

/-- **It is natural.** -/
theorem raisedWeight_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) :
    raisedWeight R hR f (X.map φ x) s.1 =
      raisedWeight R hR f x (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  simp only [raisedWeight, pointValue_val]
  rw [(raisedWeightMargins R hR f).choice_map]

/-- It is positive. -/
theorem raisedWeight_pos {L : SimplexCategoryᵒᵖ} (x : X.obj L) (u : Fin (L.unop.len + 1) → ℝ) :
    0 < raisedWeight R hR f x u := by
  have h : max (f.value x (simplexPoint u)) 0 <
      pointValue ((raisedWeightMargins R hR f).choice x) u :=
    ((raisedWeightMargins R hR f).allows_choice x (simplexPoint u)).2
  show 0 < 1 + _
  linarith [le_max_right (f.value x (simplexPoint u)) 0]

/-- **It is above the function and one above a value which the margins allow.** -/
theorem raisedWeight_spec {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    f.value x s ≤ raisedWeight R hR f x s.1 ∧
      R.Allows x s (raisedWeight R hR f x s.1 - 1) := by
  obtain ⟨h₁, h₂⟩ := (raisedWeightMargins R hR f).allows_choice x s
  simp only [raisedWeight, pointValue_val, add_sub_cancel_left]
  have h₃ : max (f.value x s) 0 < (raisedWeightMargins R hR f).choice x s := h₂
  exact ⟨by linarith [le_max_left (f.value x s) 0], h₁⟩

end Weight

end TangleGeneral.Higher

end
