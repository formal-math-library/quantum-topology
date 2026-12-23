import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceMember
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShiftedLower

/-!
# The drawing of the faces is that of their ends in two colours

A face of the source of the halves is drawn as the product of its ends with its intervals of time,
and the move along the edge moves these intervals.  So the drawing of the faces times the edge is
the configurations of the ends in two colours, labelled by the ends at the turns and read as
curves without horizontal points.

## Main results

* `TangleGeneral.DimensionOne.shiftedMember_eq_markedSlices`: the value at one simplex.
* `TangleGeneral.DimensionOne.facesShifted_lowerReading`: the drawing of the faces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
  TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.DimensionOne

section Member

variable {k : ℕ} {K : Fin (k + 1) → SimplexCategory} {l : SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l.len}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (ψ : K (Fin.last k) ⟶ ⦋1⦌)

/-- The move of the heights moves the intervals of time along the edge. -/
theorem intervals_timeShift (φ : l ⟶ ⦋1⦌) (I : ∀ i : Fin k, IntSimplex (K i.castSucc).len l.len) :
    (timeShift k l φ).intervals
        (IntSimplex.snocFamily (K := fun i ↦ (K i).len) I (halfInterval l.len ψ)) (Fin.last k) =
      shiftedInterval ψ φ := by
  have hinv : ∀ (s : ExtSimplex l.len) (t : ℝ),
      (timeShift k l φ).inv (Fin.last k) s t = t + 4 * edgeTime l φ s.1 := fun s t ↦ by
    have h := (timeShift k l φ).toFun_inv (Fin.last k) s t
    rw [timeShift_toFun_last] at h
    linarith
  refine IntSimplex.ext ?_ ?_
  · funext j s
    refine (hinv s _).trans ?_
    rw [IntSimplex.snocFamily_last (K := fun i ↦ (K i).len)]
    rfl
  · funext j s
    refine (hinv s _).trans ?_
    rw [IntSimplex.snocFamily_last (K := fun i ↦ (K i).len)]
    rfl

/-- **A face times the edge is drawn as the product of its ends.** -/
theorem shiftedMember_eq_markedSlices (φ : l ⟶ ⦋1⦌)
    (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l)) (t : (turns k).obj (op l))
    (ht : turnsOf t = signedTurnsOf u)
    (h : ¬ Function.Surjective ψ.toOrderHom ∨ HasStrandsAlone σ) :
    shiftedMember hm ψ φ u =
      (((markedSlices k).app (op K)).app (op l)
        (labelEnds (signedTurnsOf u)
          (endsConfiguration hm (turnDirections t) (sum_turnDirections_sq t) ψ),
          shiftedInterval ψ φ)).1 := by
  rw [shiftedMember, halfMember_eq_markedSlices hm (signedTurnsOf u) u.2 (turnDirections t)
    (sum_turnDirections_sq t) (fun s ↦ funext fun i ↦ ?_) (signsOf u) h]
  · refine (moveMarked_markedSlices (c := ContinuousMap.id _) (hc := fun _ ↦ rfl)
      (y := (labelEnds (signedTurnsOf u)
        (endsConfiguration hm (turnDirections t) (sum_turnDirections_sq t) ψ),
          halfInterval l.len ψ)) (timeShift k l φ) (timeShift_toFun_castSucc φ)
      fun s x ↦ ?_).trans ?_
    · rw [show (timeShift k l φ).toFun (Fin.last k) s = fun t ↦ t - 4 * edgeTime l φ s.1 from
        funext (timeShift_toFun_last φ s)]
      simp
    · exact congrArg (fun J ↦ (((markedSlices k).app (op K)).app (op l)
        (labelEnds (signedTurnsOf u)
          (endsConfiguration hm (turnDirections t) (sum_turnDirections_sq t) ψ), J)).1)
        (intervals_timeShift ψ φ _)
  · refine Eq.trans ?_ (start_turnMember (signedTurnsOf u) u.2 s i)
    change Generation.startVector (turnsOf t s) _ = _
    rw [ht]
    rfl

end Member

variable {k : ℕ}

/-- **The drawing of the faces is that of their ends in two colours.** -/
theorem facesShifted_lowerReading :
    Functor.whiskerRight (facesShifted (halfLower k).ι) (tensorRight (signedTurns k)) ≫
        lowerReading k =
      overParameter (faceEnds k) ≫ Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
        ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsLabelled k ≫ markedSlices k ≫
          Sub.homOfLE (regularCurves_le_minimaCurves k) := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  exact shiftedMember_eq_markedSlices (K := K.unop) z.1.1.1.1.2 z.1.1.1.2.down
    (SSet.stdSimplex.objEquiv z.1.2) z.2 ((forgetSign 0 k).app L z.2) rfl z.1.1.2

end TangleGeneral.DimensionOne
