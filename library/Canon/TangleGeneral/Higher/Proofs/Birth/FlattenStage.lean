import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenBoxed
import Canon.TangleGeneral.Higher.Proofs.Birth.Moved

/-!
# The flattening move

Magnifying by `1 + Λ` the last time less the profile at the axis coordinate is a diffeomorphism of
the positions at each parameter, with `unflattenMove` as inverse.

## Main definitions

* `TangleGeneral.Higher.flattenMove`, `unflattenMove`: the move and its inverse.

## Main results

* `TangleGeneral.Higher.injective_fderiv_flattenMove`: it is an immersion.
-/

open Set Filter HigherBord Function
open CobordismGeneral (IsAxisFunction axisRestriction)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {d l : ℕ} {E : Type*} {ax last : Fin d} {g : ℝ × E → ℝ} {a : E → ℝ}

/-- The move magnifying the last time less the profile at the axis coordinate. -/
def flattenMove (ax last : Fin d) (g : ℝ × E → ℝ) (a : E → ℝ) (q : (Fin d → ℝ) × E) :
    Fin d → ℝ :=
  update q.1 last (q.1 last + a q.2 * (q.1 last - g (q.1 ax, q.2)))

/-- The move back. -/
def unflattenMove (ax last : Fin d) (g : ℝ × E → ℝ) (a : E → ℝ) (q : (Fin d → ℝ) × E) :
    Fin d → ℝ :=
  update q.1 last ((q.1 last + a q.2 * g (q.1 ax, q.2)) / (1 + a q.2))

/-- Going back undoes the move. -/
theorem unflattenMove_flattenMove (hne : ax ≠ last) {y : Fin d → ℝ} {w : E} (h0 : 0 ≤ a w) :
    unflattenMove ax last g a (flattenMove ax last g a (y, w), w) = y := by
  have : (1 + a w) ≠ 0 := by linarith
  simp only [unflattenMove, flattenMove, update_self, update_of_ne hne, update_idem,
    update_eq_self_iff]
  field_simp
  ring

/-- The move undoes going back. -/
theorem flattenMove_unflattenMove (hne : ax ≠ last) {y : Fin d → ℝ} {w : E} (h0 : 0 ≤ a w) :
    flattenMove ax last g a (unflattenMove ax last g a (y, w), w) = y := by
  have : (1 + a w) ≠ 0 := by linarith
  simp only [unflattenMove, flattenMove, update_self, update_of_ne hne, update_idem,
    update_eq_self_iff]
  field_simp
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The move is smooth. -/
theorem contDiff_flattenMove (hg : ContDiff ℝ ∞ g) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (flattenMove ax last g a) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : (Fin d → ℝ) × E ↦ q.1 i := fun i ↦
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  refine contDiff_pi.2 fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i last
  · simpa [flattenMove] using (hc i).add ((ha.comp contDiff_snd).mul
      ((hc i).sub (hg.comp ((hc ax).prodMk contDiff_snd))))
  · simpa [flattenMove, hi] using hc i

/-- **It is an immersion at each parameter.** -/
theorem injective_fderiv_flattenMove (hg : ContDiff ℝ ∞ g) (ha : ContDiff ℝ ∞ a)
    (hne : ax ≠ last) (y : Fin d → ℝ) {w : E} (h0 : 0 ≤ a w) :
    Injective (fderiv ℝ (fun z ↦ flattenMove ax last g a (z, w)) y) := by
  have hT : ∀ {f : (Fin d → ℝ) × E → Fin d → ℝ}, ContDiff ℝ ∞ f → ∀ z,
      HasFDerivAt (fun z ↦ f (z, w)) (fderiv ℝ (fun z ↦ f (z, w)) z) z := fun hf z ↦
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) z).hasFDerivAt
  have hU : ContDiff ℝ ∞ fun z : Fin d → ℝ ↦ unflattenMove ax last g a (z, w) := by
    have hc : ∀ i, ContDiff ℝ ∞ fun z : Fin d → ℝ ↦ z i := contDiff_apply ℝ ℝ
    refine contDiff_pi.2 fun i ↦ ?_
    obtain rfl | hi := eq_or_ne i last
    · simpa [unflattenMove] using ((hc i).add (contDiff_const.mul
        (hg.comp ((hc ax).prodMk contDiff_const)))).div_const (1 + a w)
    · simpa [unflattenMove, hi] using hc i
  have hcomp := HasFDerivAt.comp y (hU.differentiable (by simp) _).hasFDerivAt
    (hT (contDiff_flattenMove (ax := ax) (last := last) hg ha) y)
  have hid := hcomp.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ unflattenMove_flattenMove hne h0))
  intro v v' h
  have e := DFunLike.congr_fun hid v
  rw [ContinuousLinearMap.comp_apply, h] at e
  simpa using e.symm.trans (DFunLike.congr_fun hid v')

end TangleGeneral.Higher
