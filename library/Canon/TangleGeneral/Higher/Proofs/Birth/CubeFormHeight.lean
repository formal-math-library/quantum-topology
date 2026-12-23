import Canon.Lemmas.CobordismGeneral.Sites.AxisBilin
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear

/-!
# Heights with a cubic profile and a form

The height which is the cube of the coordinate of the axis plus a form is the reference for data
at a birth: its Hessian at the origin is the symmetrised form and along the axis it is the cube.

## Main definitions

* `TangleGeneral.Higher.cubeFormHeight p A`: **the height with a cubic profile and a form.**
-/

open Set Function Matrix Canon.Bordism CobordismGeneral
open CobordismGeneral.Generation (Coord)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {n : ℕ} {p : Fin (n + 1)}

/-- The cube of the coordinate of the axis plus a form. -/
def cubeFormHeight (p : Fin (n + 1)) (A : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)
    (y : Coord (n + 1)) : ℝ :=
  y p ^ 3 + A y y

/-- It is smooth, jointly in the form. -/
theorem contDiff_cubeFormHeight : ContDiff ℝ ∞
    fun q : Coord (n + 1) × (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ↦
      cubeFormHeight p q.2 q.1 :=
  (((contDiff_apply ℝ ℝ p).comp contDiff_fst).pow 3).add
    ((contDiff_snd.clm_apply contDiff_fst).clm_apply contDiff_fst)

/-- Its Hessian at the origin. -/
theorem fderiv_fderiv_cubeFormHeight (A : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)
    (u w : Coord (n + 1)) :
    fderiv ℝ (fderiv ℝ (cubeFormHeight p A)) (Pi.single p 0) u w = A u w + A w u := by
  refine ((Sites.fderiv_fderiv_axisBilin (g := fun t : ℝ ↦ t ^ 3)
    (contDiff_id.pow 3) _ u w).trans ?_)
  have e : deriv (fun t : ℝ ↦ t ^ 3) = fun t ↦ 3 * t ^ 2 := funext fun t ↦ by simp
  rw [e]
  simp

/-- Along the axis it is the cube, where the form vanishes on the axis. -/
theorem axisRestriction_cubeFormHeight {A : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}
    (h : A (Pi.single p 1) (Pi.single p 1) = 0) :
    axisRestriction (cubeFormHeight p A) p = fun t ↦ t ^ 3 :=
  funext fun t ↦ by
    simp [axisRestriction, cubeFormHeight, single_eq_smul p t, h]

/-- Its third derivative along the axis is six. -/
theorem iteratedDeriv_three_cube (t : ℝ) : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) t = 6 := by
  simp [iteratedDeriv_pow]

end TangleGeneral.Higher

end
