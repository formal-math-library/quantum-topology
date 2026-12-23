import Canon.TangleGeneral.Higher.Proofs.Birth.DualProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.StarLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.EndValue
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners

/-!
# The data of the starts at the end of a leg in a meet

Natural slots of families and natural parameters of a meet give natural intervals of the starts
before the factors of the squeeze; the slots of the new middle families are such slots.  A move of
framings from one family whose marks at the end are those carried by the chosen maps, and whose
planes at the points are lifts along the slopes of the products at the end, has these marks as the
values of its source at the time one.

## Main results

* `TangleGeneral.Higher.meetEndIntervals_natural`: **natural intervals of starts.**
* `TangleGeneral.Higher.DualBase.mark_sourceLabel_one`: **the marks at the time one.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}

section Intervals

variable {ι : Type} [Finite ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) {X : SSet.{0}} (φ : X ⟶ (meetFrameSet p g : SSet.{0}))
  (σ : X ⟶ Canon.discreteSSet
    (OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d))

/-- **The intervals of the starts at natural parameters and slots are natural**, as those of the
new middle families are. -/
theorem meetEndIntervals_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X.obj L) :
    meetEndIntervals hone (φ.app L' (X.map f x))
        (σ.app L' (X.map f x) :
          OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d).1 =
      fun a ↦ (meetEndIntervals hone (φ.app L x)
        (σ.app L x : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d).1 a).spatial
          f.unop.toOrderHom := by
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact meetEndIntervals_map hone (φ.app L x) _ f

end Intervals

namespace DualBase

variable {ι : Type} [Fintype ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {hone : ∃ a, g a = 1}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})}
  {R₀ : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : ι}
  (G : DualBase S (Fin.last (k + m)) R₀ a₀)

/-- **The marks of the source at the time one** are those carried by the chosen maps, when these
are the marks of the end, the products at the end are those of the slopes and the planes at the
points are lifts along them. -/
theorem mark_sourceLabel_one (hp : (p : ℕ) ≤ m) (hR : R₀ a₀ = slopeMatrix p 1)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (z : (meetFrameSet p g : SSet.{0}).obj L)
    {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0) (x : ExtSimplex L.unop.len) {a : ℝ}
    (hframing : (G.ends D).endFraming x.1 = meetEndFraming (startDir (smoothPoint z x).1)
      (meetFraming (p := p) hone (startDir (smoothPoint z x).1)))
    (hproduct : (G.ends D).endProduct x.1 = meetValueProduct (startDir (smoothPoint z x).1)
      (meetFraming (p := p) hone (startDir (smoothPoint z x).1))
      (meetMapFactor p hone (startDir (smoothPoint z x).1)) a)
    (hsrc : ∀ w, (sourcePlanes (G.point_mem D) x).1 w = 0 → ∃ y,
      euclidVectorL (k + (m + 1 + 1)) (slopeLift (Fin.last (k + m)) a *ᵥ y) = w)
    (hmark : G.endMark D x = (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
        ((meetValue hone z x.1).comp (axisShift (meetValue hone z x.1)))))
      (shearRowMark p (meetValue hone z x.1) v)) :
    (sourceLabel (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem_source (fun _ ↦ 1) D)
        x).1.1.2 =
      (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          ((meetValue hone z x.1).comp (axisShift (meetValue hone z x.1)))))
        (shearRowMark p (meetValue hone z x.1) v) := by
  obtain ⟨i, hi⟩ := id hone
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec hone (smoothPoint z x).2
  have h1 := hi ▸ hdual i
  rw [meetValue_eq] at hmark ⊢
  refine Eq.trans ?_ (DualEnds.valueAt_eq_carriedMark h1 hδ hp hR
    (τ := StraightFrame.moveTime fun _ ↦ (1 : ℝ)) (u := x.1) ?_ hframing hproduct hv hv₂ hlast
    hsrc ((sourceLabel (G.family D) (G.point D) (G.point_mem D) x).1.1.2))
  · exact congrArg ((G.ends D).valueAt R₀ a₀ (StraightFrame.moveTime fun _ ↦ (1 : ℝ))
      (sourcePlanes (G.point_mem D) x) x.1
      (sourceLabel (G.family D) (G.point D) (G.point_mem D) x).1.1.2) hmark
  · simp [DualEnds.rowClock, StraightFrame.moveTime, acrossScale_one, pieceClock_one]

end DualBase

end TangleGeneral.Higher

end
