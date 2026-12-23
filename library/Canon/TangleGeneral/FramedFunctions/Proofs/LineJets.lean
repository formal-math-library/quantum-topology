import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.ChangedJet
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic

/-!
# Critical data in one variable

A chart of one variable is known along its line: the last time is critical exactly when its
derivative along the line vanishes, and then the Hessian and the cubic term are the second and the
third derivative along the line times the square and the cube of the coordinate.

## Main definitions

* `TangleGeneral.FramedFunctions.timeDeriv c j`: a derivative of the time along the line.

## Main results

* `TangleGeneral.FramedFunctions.fderiv_time_one_eq_zero_iff`: where the time is critical.
* `TangleGeneral.FramedFunctions.hessian_criticalData_one`,
  `cubic_criticalData_one`: the data there.
-/

open Filter Canon.Bordism CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {c : (Fin 1 → ℝ) → Ambient 1} {L : Type}

/-- The derivative of an order of the time of a chart of one variable along its line. -/
def timeDeriv (c : (Fin 1 → ℝ) → Ambient 1) (j : ℕ) : ℝ :=
  iteratedDeriv j (fun r : ℝ ↦ (c (r • 1)).2 0) 0

/-- A vector with one coordinate is a multiple of the vector of ones. -/
theorem eq_apply_zero_smul_one (u : Fin 1 → ℝ) : u = u 0 • 1 :=
  funext fun i ↦ by simp [Fin.fin_one_eq_zero i]

/-- The line through the vector of ones has that vector as velocity. -/
theorem hasDerivAt_smul_one (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r • (1 : Fin 1 → ℝ)) 1 r := by
  simpa using (hasDerivAt_id r).smul_const (1 : Fin 1 → ℝ)

/-- The first derivative along the line is the differential at the vector of ones. -/
theorem timeDeriv_one (hc : DifferentiableAt ℝ (fun ξ ↦ (c ξ).2 0) 0) :
    timeDeriv c 1 = fderiv ℝ (fun ξ ↦ (c ξ).2 0) 0 1 := by
  rw [timeDeriv, iteratedDeriv_one]
  exact (hc.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_smul_one 0)
    (zero_smul ℝ (1 : Fin 1 → ℝ)).symm).deriv

/-- The time is critical exactly when its derivative along the line vanishes. -/
theorem fderiv_time_one_eq_zero_iff (hc : DifferentiableAt ℝ (fun ξ ↦ (c ξ).2 0) 0) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last 0)) 0 = 0 ↔ timeDeriv c 1 = 0 := by
  rw [timeDeriv_one hc]
  refine ⟨fun h ↦ by simpa using DFunLike.congr_fun h 1,
    fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩
  rw [eq_apply_zero_smul_one u, map_smul,
    show fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last 0)) 0 1 = 0 from h]
  simp

/-- The Hessian is the second derivative along the line times both coordinates. -/
theorem hessian_criticalData_one (hc : ContDiffAt ℝ 3 (fun ξ ↦ (c ξ).2 0) 0) (a : L)
    (u v : Fin 1 → ℝ) :
    (criticalData (n := 0) c a).hessian u v = timeDeriv c 2 * (u 0 * v 0) := by
  set f : (Fin 1 → ℝ) → ℝ := fun ξ ↦ (c ξ).2 0
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsecond : timeDeriv c 2 = fderiv ℝ (fderiv ℝ f) 0 1 1 := by
    have hev : deriv (fun r : ℝ ↦ f (r • 1)) =ᶠ[𝓝 0] fun r : ℝ ↦ fderiv ℝ f (r • 1) 1 := by
      have h3 : ∀ᶠ y in 𝓝 ((0 : ℝ) • (1 : Fin 1 → ℝ)), ContDiffAt ℝ 3 f y := by
        rw [zero_smul]
        exact hc.eventually (by simp)
      filter_upwards [(hasDerivAt_smul_one 0).continuousAt.eventually h3] with r hr
      exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_smul_one r)).deriv
    have hd : HasDerivAt (fun r : ℝ ↦ fderiv ℝ f (r • (1 : Fin 1 → ℝ)))
        (fderiv ℝ (fderiv ℝ f) 0 1) 0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_smul_one 0)
        (zero_smul ℝ (1 : Fin 1 → ℝ)).symm
    have hz : HasDerivAt (fun _ : ℝ ↦ (1 : Fin 1 → ℝ)) 0 0 := hasDerivAt_const _ _
    change iteratedDeriv 2 (fun r : ℝ ↦ f (r • 1)) 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    refine (hd.clm_apply hz).deriv.trans ?_
    rw [map_zero, add_zero]
  change fderiv ℝ (fun ξ ↦ fderiv ℝ f ξ v) 0 u = _
  rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : Fin 1 → ℝ))).fderiv, hsecond]
  conv_lhs => rw [eq_apply_zero_smul_one u, eq_apply_zero_smul_one v]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply, map_smul,
    smul_apply, smul_eq_mul]
  ring

/-- At a critical point the cubic term is the third derivative along the line times the cube of
the coordinate. -/
theorem cubic_criticalData_one (hc : ContDiffAt ℝ 3 (fun ξ ↦ (c ξ).2 0) 0)
    (h1 : timeDeriv c 1 = 0) (a : L) (u : Fin 1 → ℝ) :
    (criticalData (n := 0) c a).cubic u = timeDeriv c 3 * u 0 ^ 3 := by
  set f : (Fin 1 → ℝ) → ℝ := fun ξ ↦ (c ξ).2 0
  have h0 : fderiv ℝ f 0 = 0 :=
    (fderiv_time_one_eq_zero_iff (hc.differentiableAt (by simp))).2 h1
  have h : ∀ v, iteratedDeriv 3 (fun s : ℝ ↦ f (s • v)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 v v v := fun v ↦ by
    simpa using CobordismGeneral.FramedFunctions.iteratedDeriv_three_line_eq hc h0 v
  change iteratedDeriv 3 (fun s : ℝ ↦ f (s • u)) 0 = _
  rw [timeDeriv, h, show iteratedDeriv 3 (fun r : ℝ ↦ (c (r • 1)).2 0) 0 = _ from h 1]
  conv_lhs => rw [eq_apply_zero_smul_one u]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

end TangleGeneral.FramedFunctions
