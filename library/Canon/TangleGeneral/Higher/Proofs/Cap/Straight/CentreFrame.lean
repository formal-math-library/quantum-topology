import Canon.TangleGeneral.Higher.Proofs.Cap.Step
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Proj

/-!
# The turns at the centres of bowls and their frames

The centres of a family of bowls of framed tangles are horizontal points, and the planes at the
starts of their turns are the normal planes of the centre planes, so they are smooth in the
parameter.  A smooth family of paths of frames with these turns frames a family of small bowls,
and its planes are those of the framing at the centres.

## Main results

* `TangleGeneral.Higher.IsBowlFamily.isSmooth_capTurnAt_centre`: the starts move smoothly.
* `TangleGeneral.Higher.IsSmallBowl.isFramedBowl_frameTurn`: paths of frames frame small bowls.
* `TangleGeneral.Higher.IsBowlFamily.framing_centre`: their planes are those of the framing.
-/

open CategoryTheory Simplicial Opposite Function HigherBord HigherTangle
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-- The Euclidean vector of box coordinates, as a Euclidean point with no others. -/
theorem euclid_zero_eq_euclidVectorL {N : ℕ} (w : Fin N → ℝ) :
    euclid 0 N ((0 : Fin 0 → ℝ), w) = euclidVectorL N w := by
  ext (i | i)
  exacts [i.elim0, rfl]

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {z : TangSimplex 0 k (n + 1) K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  (h : IsBowlFamily (d := k + n) z.toPBordSimplex c)
include h

/-- The centres are points with horizontal vertical spaces. -/
theorem IsBowlFamily.mem_and_horizontal (s : ExtSimplex l) :
    (((0 : Fin 0 → ℝ), c s, s) : Total 0 (k + (n + 1)) l) ∈ z.M ∧
      ∀ v ∈ verticalSpace z.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last (k + n)) = 0 :=
  ⟨h.mem s, fun _ hv ↦ h.centre_horizontal s hv⟩

/-- The start of the turn at a centre is the normal plane of the centre plane. -/
theorem IsBowlFamily.toSubmodule_capTurnAt_centre (s : ExtSimplex l) :
    ((capTurnAt z (horizontalPointOf z (c s) s (h.mem_and_horizontal s))).1 0).toSubmodule =
      (centrePlane (d := k + n) z.toPBordSimplex c s)ᗮ := by
  rw [capTurnAt_apply]
  refine ((z.framing s).map_zero_eq _).trans (congrArg Submodule.orthogonal ?_)
  refine (z.tangentSpace_fibre_eq (h.mem s)).trans (congrArg (Submodule.map · _) ?_)
  exact LinearMap.ext fun v ↦ (congrArg (euclid 0 _) (Prod.ext (Subsingleton.elim _ _) rfl :
    v = ((0 : Fin 0 → ℝ), v.2))).trans (euclid_zero_eq_euclidVectorL v.2)

/-- The projection at the start of the turn at a centre is that along the centre plane. -/
theorem IsBowlFamily.capTurnAt_centre_zero (s : ExtSimplex l) :
    ((capTurnAt z (horizontalPointOf z (c s) s (h.mem_and_horizontal s))).1 0).1 =
      1 - (euclidVectorL _).comp
        ((centreProj (d := k + n) z.toPBordSimplex c s).comp (boxCoords _)) := by
  have hp : (euclidVectorL (k + n + 1)).comp
      ((centreProj (d := k + n) z.toPBordSimplex c s).comp (boxCoords (k + n + 1))) =
      (centrePlane (d := k + n) z.toPBordSimplex c s).starProjection :=
    ContinuousLinearMap.ext fun v ↦ (euclidVectorL_centreProj s _).trans
      (congrArg _ (euclidVectorL_boxCoords v))
  refine Eq.trans ?_ (congrArg (1 - ·) hp.symm)
  refine Eq.trans ?_ (Submodule.starProjection_orthogonal' _)
  refine (ContinuousLinearMap.IsStarProjection.ext_iff
    ((capTurnAt z (horizontalPointOf z (c s) s (h.mem_and_horizontal s))).1 0).2.1
      isStarProjection_starProjection).2 ?_
  rw [Submodule.range_starProjection]
  exact h.toSubmodule_capTurnAt_centre s

/-- **The starts of the turns at the centres move smoothly.** -/
theorem IsBowlFamily.isSmooth_capTurnAt_centre :
    ExtSimplex.IsSmooth fun s ↦
      ((capTurnAt z (horizontalPointOf z (c s) s (h.mem_and_horizontal s))).1 0).1 := by
  obtain ⟨P, hP, hP'⟩ := h.isSmooth_centreProj
  refine ⟨fun y ↦ 1 - (euclidVectorL _).comp ((P y).comp (boxCoords _)),
    contDiff_const.sub (contDiff_const.clm_comp (hP.clm_comp contDiff_const)), fun s ↦ ?_⟩
  refine Eq.trans ?_ (h.capTurnAt_centre_zero s).symm
  exact congrArg (fun A ↦ 1 - (euclidVectorL _).comp (A.comp (boxCoords _))) (hP' s)

/-- **The planes of paths of frames with the turns at the centres are those of the framing.** -/
theorem IsBowlFamily.framing_centre {x : C(ExtSimplex l, CapFrames k n)}
    (hx : ∀ s, CapFrames.plane (x s) =
      capTurnAt z (horizontalPointOf z (c s) s (h.mem_and_horizontal s)))
    (s : ExtSimplex l) (hv : euclidVectorL _ (c s) ∈ fibre z.M s) (t : I) :
    (z.framing s).toFun ⟨euclidVectorL _ (c s), hv⟩ t =
      normalPlaneOf (injective_frameTurn x (s, t)) := by
  have e := congrArg (fun γ : CapTurn k n ↦ γ.1 t) (hx s)
  refine Eq.trans (congrArg (fun p ↦ (z.framing s).toFun p t) ?_) e.symm
  exact Subtype.ext (euclid_zero_eq_euclidVectorL (c s)).symm

omit h

/-- **Paths of frames with the turns at the centres frame a small bowl.** -/
theorem IsSmallBowl.isFramedBowl_frameTurn
    (h : IsSmallBowl (d := k + n) z.toPBordSimplex c)
    (x : (smoothFrameSet k n : SSet.{0}).obj (op ⦋l⦌))
    (hx : ∀ s, CapFrames.plane ((show C(ExtSimplex l, CapFrames k n) from x.1) s) =
      capTurnAt z (horizontalPointOf z (c s) s (h.toIsBowlFamily.mem_and_horizontal s))) :
    IsFramedBowl (d := k + n) z.toPBordSimplex c fun s ↦ frameTurn x.1 (s, 0) where
  toIsSmallBowl := h
  smooth_frame := ⟨fun y ↦ (horizontalIncl k n).comp (frameDir x.1 y),
    contDiff_const.clm_comp (contDiff_frameDir x), fun s ↦ (frameTurn_zero x.1 s).symm⟩
  injective_frame s := injective_frameTurn x.1 (s, 0)
  frame_range s := by
    have e := congrArg (fun γ : CapTurn k n ↦ (γ.1 0).toSubmoduleᗮ) (hx s)
    simp only [CapFrames.plane_apply, toSubmodule_normalPlaneOf,
      h.toIsBowlFamily.toSubmodule_capTurnAt_centre, Submodule.orthogonal_orthogonal] at e
    exact e

end TangleGeneral.Higher
