/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Closure
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.HopfPair

/-!
# The points on the sphere in the chart at a Hopf circle

On the sphere the points of a root system are the rays of `(exp (iθ), y)`, `y` the quotient of
the root by `‖x‖`.  This loop of points has the braid of the system, and it stays in the solid
torus about the circle `y = 0` where the roots are small against `x`.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.rayLoop`: the quotients.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.IsTameRadius.hasPlaneBraid_rayLoop`: the braid.
* `SkeinStructure.PlaneCurve.RootSystem.IsTameRadius.sphereCurve_eq_sphereRay`: the rays.
-/

open scoped ContDiff
open Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Braid

namespace RootSystem

variable {n : ℕ}

/-- The roots on the sphere divided by `‖x‖`. -/
def rayLoop (S : RootSystem n) (r : ℝ) (i : Fin n) (θ : ℝ) : ℂ :=
  S.root i (S.param (S.levelRadius i 1 r θ) θ) / ((S.levelRadius i 1 r θ ^ S.N : ℝ) : ℂ)

variable {S : RootSystem n} {δ r : ℝ} (h : S.IsTameRadius δ) (hr : 0 < r) (hrδ : r < δ)
include h hr hrδ

/-- The points on the sphere are positive multiples of `(exp (iθ), y)`. -/
theorem IsTameRadius.spherePair_eq_smul (i : Fin n) (θ : ℝ) :
    S.spherePair r i θ = (S.levelRadius i 1 r θ ^ S.N / r ^ S.N) •
      (Complex.exp (θ * Complex.I), S.rayLoop r i θ) := by
  have hρ : ((S.levelRadius i 1 r θ ^ S.N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (h.levelRadius_pos hr hrδ zero_le_one i θ) _).ne'
  refine Prod.ext ?_ ?_
  · simp only [spherePair, Prod.smul_fst, smul_eq_mul, param_pow, Complex.real_smul]
    push_cast
    ring
  · simp only [spherePair, rayLoop, Prod.smul_snd, smul_eq_mul, Complex.real_smul]
    push_cast at hρ ⊢
    field_simp

/-- The roots on the sphere divided by its radius are the quotients drawn in the disc. -/
theorem IsTameRadius.levelLoop_eq_diskPoint :
    S.levelLoop 1 r = fun i θ => diskPoint 1 (S.rayLoop r i θ) := by
  funext i θ
  set c : ℝ := S.levelRadius i 1 r θ ^ S.N / r ^ S.N with hc
  have hc0 : 0 < c := div_pos (pow_pos (h.levelRadius_pos hr hrδ zero_le_one i θ) _) (pow_pos hr _)
  have e : S.levelLoop 1 r i θ = c • S.rayLoop r i θ := by
    have h1 := congrArg Prod.snd (h.spherePair_eq hr hrδ i θ)
    rw [h.spherePair_eq_smul hr hrδ] at h1
    exact h1.symm
  have hlev := h.level_eq hr hrδ zero_le_one i θ
  rw [one_mul, e, norm_smul, Real.norm_of_nonneg hc0.le, ← hc] at hlev
  have hs : Real.sqrt (1 + 1 * ‖S.rayLoop r i θ‖ ^ 2) = c⁻¹ := by
    rw [show 1 + 1 * ‖S.rayLoop r i θ‖ ^ 2 = c⁻¹ ^ 2 by
      field_simp
      linear_combination hlev, Real.sqrt_sq (inv_nonneg.2 hc0.le)]
  rw [e, diskPoint, hs, inv_inv]

/-- The quotients form a loop of points. -/
theorem IsTameRadius.isPlaneLoop_rayLoop : IsPlaneLoop S.perm (S.rayLoop r) := by
  have hl := h.isPlaneLoop_levelLoop hr hrδ zero_le_one
  refine ⟨fun i => ?_, fun θ i j e => hl.injective θ i j ?_, fun i θ => ?_⟩
  · have hρ : ContDiff ℝ ∞ fun θ => S.levelRadius i 1 r θ :=
      ContDiff.comp (g := fun p : ℝ × ℝ => S.levelRadius i 1 r p.2) (f := fun θ => ((0 : ℝ), θ))
        (h.contDiff_levelRadius hr hrδ i (c := fun _ => (1 : ℝ)) contDiff_const
          fun _ => zero_le_one) (contDiff_const.prodMk contDiff_id)
    have hne : ∀ θ, ((S.levelRadius i 1 r θ ^ S.N : ℝ) : ℂ) ≠ 0 := fun θ =>
      Complex.ofReal_ne_zero.2 (pow_pos (h.levelRadius_pos hr hrδ zero_le_one i θ) _).ne'
    have e : S.rayLoop r i = fun θ => S.levelLoop 1 r i θ * ((r ^ S.N : ℝ) : ℂ) /
        ((S.levelRadius i 1 r θ ^ S.N : ℝ) : ℂ) := by
      funext θ
      rw [levelLoop, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (pow_pos hr _).ne')]
      rfl
    rw [e]
    simp only [div_eq_mul_inv]
    exact ((hl.contDiff i).mul contDiff_const).mul
      ((Complex.ofRealCLM.contDiff.comp (hρ.pow _)).inv hne)
  · rw [h.levelLoop_eq_diskPoint hr hrδ]
    exact congrArg (diskPoint 1) e
  · simp only [rayLoop, h.levelRadius_add_two_pi hr hrδ zero_le_one, param_add_two_pi]
    rw [h.shift]
    exact param_mem_ball S (by
      rw [abs_of_pos (h.levelRadius_pos hr hrδ zero_le_one _ θ)]
      exact h.levelRadius_lt hr hrδ zero_le_one _ θ) θ

/-- A braid of the small loops is the braid of the quotients. -/
theorem IsTameRadius.hasPlaneBraid_rayLoop {β : BraidGroup n}
    (hβ : HasPlaneBraid S.perm (S.loop r) β) : HasPlaneBraid S.perm (S.rayLoop r) β := by
  have h' := h.hasPlaneBraid_levelLoop hr hrδ hβ
  rw [h.levelLoop_eq_diskPoint hr hrδ] at h'
  exact h'.of_homotopic (h.isPlaneLoop_rayLoop hr hrδ).planeHomotopic_diskPoint.symm

/-- The curves on the sphere as rays. -/
theorem IsTameRadius.sphereCurve_eq_sphereRay {Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ}
    (hΦ : ∀ q q', herm (Φ q) (Φ q') = herm q q') (i : Fin n) (t : ℝ) :
    S.sphereCurve Φ r i t = sphereRay (Φ
      (Complex.exp ((Function.minimalPeriod S.perm i * t : ℝ) * Complex.I),
        S.rayLoop r i (Function.minimalPeriod S.perm i * t))) := by
  have hc : 0 < S.levelRadius i 1 r (Function.minimalPeriod S.perm i * t) ^ S.N / r ^ S.N :=
    div_pos (pow_pos (h.levelRadius_pos hr hrδ zero_le_one i _) _) (pow_pos hr _)
  have e := sphereRay_smul hc (Φ (Complex.exp ((Function.minimalPeriod S.perm i * t : ℝ) *
    Complex.I), S.rayLoop r i (Function.minimalPeriod S.perm i * t)))
  rw [← Φ.map_smul_of_tower, ← h.spherePair_eq_smul hr hrδ] at e
  have h1 : ‖toReal (Φ (S.spherePair r i (Function.minimalPeriod S.perm i * t)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (h.sphereCurve_mem hr hrδ hΦ i t)
  rw [← e, sphereRay, h1, inv_one, one_smul]
  rfl

end RootSystem

end SkeinStructure.PlaneCurve
