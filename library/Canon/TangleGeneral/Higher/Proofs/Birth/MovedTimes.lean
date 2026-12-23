import Canon.TangleGeneral.Higher.Proofs.Birth.MemberForm
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedMarks

/-!
# Members and marks of pulled back families in the coordinates of the times

At one parameter the stage one of an isotopy without heights is a diffeomorphism of the times.  A
family pulled back along it into new boxes consists of the points of the boxes which it takes to
those of the family, and its marks are those of these points carried by the differentials of the
inverse.

## Main definitions

* `TangleGeneral.Generation.AmbientMove.timesAt φ s`, `invTimesAt φ s`: the stage one on times.

## Main results

* `TangleGeneral.Generation.AmbientMove.mem_part_moveLabelled_iff`: the points.
* `TangleGeneral.Generation.AmbientMove.exists_value_moveLabelled`, `exists_label_moveLabelled`:
  the values and the marks.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord
open CobordismGeneral (CriticalData axisRestriction ofJet)
open CobordismGeneral.Generation (Coord axisJet)
open TangleGeneral.Continuous (markProj toEuclid simplexMembers Plane)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Higher (Mark timesMatrix FramedLabel)
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Generation.AmbientMove

section Times

variable {d l : ℕ} (φ : AmbientMove 0 d l) (s : ExtSimplex l)

/-- The stage one on the times at a parameter. -/
def timesAt (y : Fin d → ℝ) : Fin d → ℝ :=
  (positionCoords 0 d (φ.toFun s 1 ((positionCoords 0 d).symm (0, y)))).2

/-- Its inverse. -/
def invTimesAt (y : Fin d → ℝ) : Fin d → ℝ :=
  (positionCoords 0 d (φ.invFun s 1 ((positionCoords 0 d).symm (0, y)))).2

/-- Positions without heights are determined by their times. -/
theorem symm_snd_positionCoords (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    (positionCoords 0 d).symm (0, (positionCoords 0 d v).2) = v := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The inverse is undone. -/
theorem timesAt_invTimesAt (y : Fin d → ℝ) : φ.timesAt s (φ.invTimesAt s y) = y := by
  rw [timesAt, invTimesAt, symm_snd_positionCoords, φ.right_inv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse undoes the stage. -/
theorem invTimesAt_timesAt (y : Fin d → ℝ) : φ.invTimesAt s (φ.timesAt s y) = y := by
  rw [timesAt, invTimesAt, symm_snd_positionCoords, φ.left_inv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The stage is smooth. -/
theorem contDiff_timesAt : ContDiff ℝ ∞ (φ.timesAt s) :=
  ((positionCoords 0 d).contDiff.comp ((φ.contDiff_stage s 1).comp
    ((positionCoords 0 d).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)))).snd

/-- So is the inverse. -/
theorem contDiff_invTimesAt : ContDiff ℝ ∞ (φ.invTimesAt s) :=
  ((positionCoords 0 d).contDiff.comp ((φ.contDiff_stage_inv s 1).comp
    ((positionCoords 0 d).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)))).snd

/-- The inverse is an immersion. -/
theorem injective_fderiv_invTimesAt (y : Fin d → ℝ) :
    Function.Injective (fderiv ℝ (φ.invTimesAt s) y) := by
  have h := fderiv_comp y ((φ.contDiff_timesAt s).differentiable (by simp) _)
    ((φ.contDiff_invTimesAt s).differentiable (by simp) y)
  rw [show φ.timesAt s ∘ φ.invTimesAt s = id from funext (φ.timesAt_invTimesAt s), fderiv_id] at h
  intro u v huv
  exact (DFunLike.congr_fun h u).trans ((congrArg _ huv).trans (DFunLike.congr_fun h v).symm)

/-- The pullback moves times by the stage one. -/
theorem pullback_eq_timesAt (y : Fin d → ℝ) :
    φ.pullback ((0 : Fin 0 → ℝ), y, s) = ((0 : Fin 0 → ℝ), φ.timesAt s y, s) :=
  Prod.ext (Subsingleton.elim _ _) rfl

end Times

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K K' : Fin (k + (n + 1)) → ℕ} (φ : AmbientMove 0 (k + (n + 1)) l)

/-- **The differentials which carry values**, on the times. -/
theorem timesMatrix_backMaps_mulVec (s : ExtSimplex l) (y u : Fin (k + (n + 1)) → ℝ) :
    timesMatrix (φ.backMaps s ((positionCoords 0 (k + (n + 1))).symm (0, y)) 0) *ᵥ u =
      fderiv ℝ (φ.invTimesAt s) (φ.timesAt s y) u := by
  let e := positionCoords 0 (k + (n + 1))
  let E : (Fin (k + (n + 1)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) _)
  let P : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _).comp e.toContinuousLinearMap
  have hE : E (φ.timesAt s y) = φ.toFun s 1 (e.symm (0, y)) := symm_snd_positionCoords _
  have hd : HasFDerivAt (φ.invTimesAt s)
      (P.comp ((fderiv ℝ (φ.invFun s 1) (E (φ.timesAt s y))).comp E)) (φ.timesAt s y) :=
    P.hasFDerivAt.comp _ ((((φ.contDiff_stage_inv s 1).differentiable (by simp)) _).hasFDerivAt.comp
      _ E.hasFDerivAt)
  rw [hd.fderiv, hE, show φ.backMaps s (e.symm (0, y)) 0 =
    fderiv ℝ (φ.invFun s 1) (φ.toFun s 1 (e.symm (0, y))) by
      show fderiv ℝ (φ.invFun s (1 - ((0 : unitInterval) : ℝ))) _ = _
      rw [Set.Icc.coe_zero, sub_zero]]
  exact (funext fun i ↦ Higher.apply_eq_timesMatrix_mulVec _ (E u) i).symm

/-- The vector of the times of a point without heights. -/
theorem toEuclid_eq_symm (e : Canon.Bordism.Ambient (k + (n + 1))) :
    toEuclid (k + (n + 1)) e = (positionCoords 0 (k + (n + 1))).symm (0, e.2) := by
  ext (i | i)
  · exact i.elim0
  · rfl

variable
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (J : ∀ i, IntSimplex (K' i) l)
  (hJ : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
  (hcut : φ.IsCutInto ρ.toPBordSimplex J)

/-- **The points of a pulled back member.** -/
theorem mem_part_moveLabelled_iff
    {act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n, Mark k n)}
    (s : ExtSimplex l) (e : Canon.Bordism.Ambient (k + (n + 1))) :
    e ∈ (simplexMembers (φ.moveLabelled ρ J hJ hcut act) s).base.part 0 ↔
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), φ.timesAt s e.2, s) ∈ ρ.M ∧ (e.2, s) ∈ boxFamily J := by
  rw [Higher.mem_part_simplexMembers_iff, ← φ.pullback_eq_timesAt s e.2]
  exact Iff.rfl

/-- **The values of a pulled back member**: those of the old points after the given map. -/
theorem exists_value_moveLabelled
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n, Mark k n))
    {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + (n + 1))} {z}
    (hz : (simplexMembers (φ.moveLabelled ρ J hJ hcut act) s).label e = some z) :
    ∃ z₀, (simplexMembers ρ s).label ((0 : ℕ → ℝ), φ.timesAt s e.2) = some z₀ ∧
      z.1.1.2 = act (((positionCoords 0 (k + (n + 1))).symm (0, e.2), s), z₀.1.1.2) := by
  have he : e ∈ (simplexMembers (φ.moveLabelled ρ J hJ hcut act) s).base.union :=
    by_contra fun he ↦ by simp [Continuous.label_simplexMembers_of_notMem _ he] at hz
  rw [Continuous.label_simplexMembers_of_mem _ he, Option.some.injEq] at hz
  obtain ⟨he₀, hρ, -⟩ := (φ.mem_part_moveLabelled_iff ρ J hJ hcut s e).1
    (Labels.union_eq_part (simplexMembers (φ.moveLabelled ρ J hJ hcut act) s).base ▸ he)
  have he' : ((0 : ℕ → ℝ), φ.timesAt s e.2) ∈ (simplexMembers ρ s).base.union := by
    rw [Labels.union_eq_part]
    exact (Higher.mem_part_simplexMembers_iff ρ s _).2 ⟨rfl, hρ⟩
  refine ⟨_, Continuous.label_simplexMembers_of_mem ρ he', ?_⟩
  rw [← hz, ← toEuclid_eq_symm]
  show act ((toEuclid _ e, s), _) = _
  refine congrArg (fun w ↦ act ((toEuclid (k + (n + 1)) e, s), (w : Labels.PathSpace _).1.1.2))
    (ρ.label_congr ?_)
  exact Prod.ext (((congrArg (φ.toFun s 1) (toEuclid_eq_symm e)).trans
    (symm_snd_positionCoords _).symm).trans
      (toEuclid_eq_symm ((0 : ℕ → ℝ), φ.timesAt s e.2)).symm) rfl

/-- **The marks of a pulled back member**: those of the old points carried by the differentials. -/
theorem exists_label_moveLabelled {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + (n + 1))} {z}
    (hz : (simplexMembers (φ.moveLabelled ρ J hJ hcut φ.followMark) s).label e = some z) :
    ∃ z₀, (simplexMembers ρ s).label ((0 : ℕ → ℝ), φ.timesAt s e.2) = some z₀ ∧
      z.1.1.2 = z₀.1.1.2.pushMatrix
        (timesMatrix (φ.backMaps s ((positionCoords 0 (k + (n + 1))).symm (0, e.2)) 0)) :=
  φ.exists_value_moveLabelled ρ J hJ hcut φ.followMark hz

end TangleGeneral.Generation.AmbientMove
