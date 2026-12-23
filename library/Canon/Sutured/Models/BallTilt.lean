/-
An isotopy of the ball that tilts its middle.
-/
import Canon.Manifold.Models.ClosedBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tilting the middle of the ball

The tilt by `τ` turns the sphere of radius `r` about the first axis by `τ π / 2` times a profile
which is one for small `r` and zero near the boundary.

## Main results

* `Sutured.BallTilt.tilt`, `Sutured.BallTilt.contMDiff_tilt_joint`: the isotopy.
* `Sutured.BallTilt.tilt_one_val_two`: it lifts a point of the equatorial plane out of it.
-/

open scoped Manifold ContDiff Topology
open Manifold

noncomputable section

namespace Sutured.BallTilt

/-- The angle of the tilt by `τ` at the point `x`. -/
def angle (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  τ * (Real.pi / 2) * Real.smoothTransition (2 - 3 * ‖x‖ ^ 2)

/-- Space turned about the first axis by the angle `θ`. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2]

/-- Turning does not change norms. -/
theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖turn θ x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [turn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Turning back undoes turning. -/
theorem turn_neg_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : turn (-θ) (turn θ x) = x := by
  ext i
  fin_cases i <;> simp [turn]
  · linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  · linear_combination x 2 * Real.sin_sq_add_cos_sq θ

/-- The tilt of space. -/
def spaceTilt (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turn (angle τ x) x

/-- The tilt does not change norms. -/
theorem norm_spaceTilt (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖spaceTilt τ x‖ = ‖x‖ :=
  norm_turn _ _

/-- The opposite tilt undoes a tilt. -/
theorem spaceTilt_neg_spaceTilt (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceTilt (-τ) (spaceTilt τ x) = x := by
  have h : angle (-τ) (spaceTilt τ x) = -angle τ x := by
    simp [angle, norm_spaceTilt]
  rw [spaceTilt, h]
  exact turn_neg_turn _ _

/-- The tilt is smooth in the parameter and the point together. -/
theorem contDiff_spaceTilt :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => spaceTilt p.1 p.2 := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => angle p.1 p.2 :=
    (contDiff_fst.mul contDiff_const).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))))
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [spaceTilt, turn] using h 0
  · simpa [spaceTilt, turn] using (hc.mul (h 1)).sub (hs.mul (h 2))
  · simpa [spaceTilt, turn] using (hs.mul (h 1)).add (hc.mul (h 2))

/-- The tilt of the ball by `τ`. -/
def tilt (τ : ℝ) : ClosedBall 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedBall 3 where
  toFun x := ClosedBall.mk (spaceTilt τ x.val) (by rw [norm_spaceTilt]; exact x.norm_val_le)
  invFun x := ClosedBall.mk (spaceTilt (-τ) x.val) (by rw [norm_spaceTilt]; exact x.norm_val_le)
  left_inv x := ClosedBall.ext (by simp [spaceTilt_neg_spaceTilt])
  right_inv x := ClosedBall.ext (by
    simpa using spaceTilt_neg_spaceTilt (-τ) x.val)
  contMDiff_toFun := ClosedBall.contMDiff_mk (m := ⊤)
    ((contDiff_spaceTilt.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff
      ClosedBall.contMDiff_val) fun x => (norm_spaceTilt τ x.val).trans_le x.norm_val_le
  contMDiff_invFun := ClosedBall.contMDiff_mk (m := ⊤)
    ((contDiff_spaceTilt.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff
      ClosedBall.contMDiff_val) fun x => (norm_spaceTilt (-τ) x.val).trans_le x.norm_val_le

/-- The underlying point of a tilted point. -/
theorem val_tilt (τ : ℝ) (x : ClosedBall 3) : (tilt τ x).val = spaceTilt τ x.val := rfl

/-- The tilts are smooth in the parameter and the point together. -/
theorem contMDiff_tilt_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × ClosedBall 3 => tilt p.1 p.2 :=
  ClosedBall.contMDiff_mk (m := ⊤)
    (contDiff_spaceTilt.comp_contMDiff
      (contMDiff_fst.prodMk_space (ClosedBall.contMDiff_val.comp contMDiff_snd)))
    fun p => (norm_spaceTilt p.1 p.2.val).trans_le p.2.norm_val_le

/-- The tilt by zero is the identity. -/
theorem tilt_zero (x : ClosedBall 3) : tilt 0 x = x :=
  ClosedBall.ext (by
    rw [val_tilt, spaceTilt, show angle 0 x.val = 0 by simp [angle]]
    ext i
    fin_cases i <;> simp [turn])

/-- Tilts fix the points near the boundary. -/
theorem tilt_of_le (τ : ℝ) {x : ClosedBall 3} (h : 2 / 3 ≤ ‖x.val‖ ^ 2) : tilt τ x = x :=
  ClosedBall.ext (by
    rw [val_tilt, spaceTilt, show angle τ x.val = 0 by
      simp [angle, Real.smoothTransition.zero_of_nonpos (x := 2 - 3 * ‖x.val‖ ^ 2) (by linarith)]]
    ext i
    fin_cases i <;> simp [turn])

/-- Tilts fix the boundary and, near it, every point. -/
theorem tilt_boundary (τ : ℝ) {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).boundary (ClosedBall 3)) :
    tilt τ x = x ∧ ∀ᶠ y in 𝓝 x, tilt τ y = y := by
  rw [ClosedBall.boundary_eq] at hx
  have h : 2 / 3 < ‖x.val‖ ^ 2 := by rw [show ‖x.val‖ = 1 from hx]; norm_num
  refine ⟨tilt_of_le τ h.le, ?_⟩
  filter_upwards [(isOpen_lt continuous_const
    ((continuous_norm.comp ClosedBall.continuous_val).pow 2)).mem_nhds h] with y hy
  exact tilt_of_le τ hy.le

/-- The point at height zero half way out on the second axis. -/
def probe : ClosedBall 3 := ClosedBall.mk !₂[0, 1 / 2, 0] (by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num)

/-- The probe lies in the open ball, in the plane. -/
theorem probe_spec : ‖probe.val‖ < 1 ∧ probe.val 2 = 0 := by
  refine ⟨?_, by simp [probe]⟩
  rw [EuclideanSpace.norm_eq]
  simp [probe, Fin.sum_univ_three]
  norm_num

/-- The full tilt lifts the probe to height one half. -/
theorem tilt_one_val_two : (tilt 1 probe).val 2 = 1 / 2 := by
  have h : Real.smoothTransition (2 - 3 * ‖probe.val‖ ^ 2) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [probe, Fin.sum_univ_three]
    norm_num
  simp [val_tilt, spaceTilt, turn, angle, h]
  simp [probe]

end Sutured.BallTilt
