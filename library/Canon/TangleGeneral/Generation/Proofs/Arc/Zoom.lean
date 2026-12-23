import Canon.Lemmas.Analysis.Hadamard
import Canon.TangleGeneral.Generation.Proofs.Arc.Basic

/-!
# Zooming into the extremum of an arc

The slope of a smooth family of curves from their starting points depends smoothly on the parameter,
so the coordinates of an arc can be zoomed at the extremum by any smooth factor, by zero to the
straight line along the velocity there.

## Main definitions

* `TangleGeneral.Generation.curveSlope`: the mean velocity from the starting point.
* `TangleGeneral.Generation.Arc.zoomPos`: the coordinates zoomed.

## Main results

* `TangleGeneral.Generation.deriv_squash_pos`: the squashing increases.
* `TangleGeneral.Generation.Arc.hasDerivAt_zoomPos`: zooming carries the velocity along.
-/

open HigherBord HigherTangle Set Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

/-- The derivative of the squashing is positive. -/
theorem deriv_squash_pos (u : ℝ) : 0 < deriv squash u := by
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hs : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 h1
  have hd : HasDerivAt squash
      ((1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2)))) / √(1 + u ^ 2) ^ 2) u := by
    have h := (hasDerivAt_id u).div (((hasDerivAt_pow 2 u).const_add 1).sqrt h1.ne') hs.ne'
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)).congr_deriv
      (by simp)
  rw [hd.deriv]
  refine div_pos ?_ (by positivity)
  have hq : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt h1.le
  rw [show 1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2))) = 1 / √(1 + u ^ 2) by
    field_simp
    nlinarith]
  positivity

section Slope

variable {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The mean velocity of a curve of a family from its starting point to a parameter. -/
def curveSlope (f : ExtSimplex l → ℝ → F) (s : ExtSimplex l) (v : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, deriv (f s) (t * v)

/-- At the starting point it is the velocity. -/
@[simp]
theorem curveSlope_zero (f : ExtSimplex l → ℝ → F) (s : ExtSimplex l) :
    curveSlope f s 0 = deriv (f s) 0 := by
  simp [curveSlope]

/-- **The mean velocities of a smooth family are a smooth family.** -/
theorem IsSmoothCurves.curveSlope {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f) :
    IsSmoothCurves fun s v => curveSlope f s v := by
  obtain ⟨G, hG, h⟩ := hf.deriv
  refine ⟨fun q => ∫ t in (0 : ℝ)..1, G (q.1, t * q.2),
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : (Fin (l + 1) → ℝ) × ℝ) (t : ℝ) => G (q.1, t * q.2))
      (hG.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))), fun s v => ?_⟩
  exact intervalIntegral.integral_congr fun t _ => h s (t * v)

/-- A curve is its starting point moved by the parameter times the mean velocity. -/
theorem smul_curveSlope {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f) (s : ExtSimplex l)
    (v : ℝ) : v • Generation.curveSlope f s v = f s v - f s 0 := by
  rw [Generation.curveSlope, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ((hf.contDiff s).differentiable (by simp) x).hasDerivAt)
    ((hf.deriv.contDiff s).continuous.intervalIntegrable 0 v)

end Slope

namespace Arc

variable {k l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool} (A : Arc K c up l)

/-- The coordinates of an arc zoomed at the extremum by a factor. -/
def zoomPos (σ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : ℝ) : Fin k → ℝ :=
  A.pos s 0 + v • curveSlope A.pos s (σ s * v)

/-- Zooming by one changes nothing. -/
theorem zoomPos_of_one {σ : ExtSimplex l → ℝ} {s : ExtSimplex l} (h : σ s = 1) (v : ℝ) :
    A.zoomPos σ s v = A.pos s v := by
  rw [zoomPos, h, one_mul, smul_curveSlope A.smooth_pos, add_sub_cancel]

/-- Zooming by zero gives the line along the velocity. -/
theorem zoomPos_of_zero {σ : ExtSimplex l → ℝ} {s : ExtSimplex l} (h : σ s = 0) (v : ℝ) :
    A.zoomPos σ s v = A.pos s 0 + v • _root_.deriv (A.pos s) 0 := by
  rw [zoomPos, h, zero_mul, curveSlope_zero]

/-- The zoomed coordinates at a nonzero factor. -/
theorem smul_zoomPos (σ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : ℝ) :
    σ s • (A.zoomPos σ s v - A.pos s 0) = A.pos s (σ s * v) - A.pos s 0 := by
  rw [zoomPos, add_sub_cancel_left, smul_smul, smul_curveSlope A.smooth_pos]

/-- The zoomed coordinates are smooth. -/
theorem smooth_zoomPos {σ : ExtSimplex l → ℝ} (hσ : ExtSimplex.IsSmooth σ) :
    IsSmoothCurves (A.zoomPos σ) := by
  obtain ⟨G, hG, hG'⟩ := A.smooth_pos
  obtain ⟨H, hH, hH'⟩ := A.smooth_pos.curveSlope
  obtain ⟨S, hS, hS'⟩ := hσ
  refine ⟨fun q => G (q.1, 0) + q.2 • H (q.1, S q.1 * q.2),
    (hG.comp (contDiff_fst.prodMk contDiff_const)).add (contDiff_snd.smul
      (hH.comp (contDiff_fst.prodMk ((hS.comp contDiff_fst).mul contDiff_snd)))), fun s v => ?_⟩
  simp only [hG', hH', hS', zoomPos]

/-- **Zooming carries the velocity along.** -/
theorem hasDerivAt_zoomPos (σ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : ℝ) :
    HasDerivAt (A.zoomPos σ s) (_root_.deriv (A.pos s) (σ s * v)) v := by
  have hd : ∀ x, HasDerivAt (A.pos s) (_root_.deriv (A.pos s) x) x := fun x =>
    ((A.smooth_pos.contDiff s).differentiable (by simp) x).hasDerivAt
  rcases eq_or_ne (σ s) 0 with h | h
  · rw [h, zero_mul, show A.zoomPos σ s = fun w => A.pos s 0 + w • _root_.deriv (A.pos s) 0 from
      funext fun w => A.zoomPos_of_zero h w]
    simpa using ((hasDerivAt_id v).smul_const (_root_.deriv (A.pos s) 0)).const_add (A.pos s 0)
  · rw [show A.zoomPos σ s = fun w => A.pos s 0 + (σ s)⁻¹ • (A.pos s (σ s * w) - A.pos s 0) from
      funext fun w => by rw [← A.smul_zoomPos, inv_smul_smul₀ h, add_sub_cancel]]
    have h1 := (((hd (σ s * v)).scomp v ((hasDerivAt_id v).const_mul (σ s))).sub_const
      (A.pos s 0)).const_smul (σ s)⁻¹ |>.const_add (A.pos s 0)
    simpa [smul_smul, inv_mul_cancel₀ h] using h1

/-- The zoomed coordinates differ at opposite parameters. -/
theorem zoomPos_ne (σ : ExtSimplex l → ℝ) (s : ExtSimplex l) {v : ℝ} (hv : v ≠ 0) :
    A.zoomPos σ s v ≠ A.zoomPos σ s (-v) := by
  intro e
  rcases eq_or_ne (σ s) 0 with h | h
  · rw [A.zoomPos_of_zero h, A.zoomPos_of_zero h, add_right_inj, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at e
    exact hv (by linarith [e.resolve_right (A.deriv_pos_ne s)])
  · refine A.pos_ne s (σ s * v) (mul_ne_zero h hv) ?_
    have h2 := A.smul_zoomPos σ s v
    rw [e, A.smul_zoomPos, sub_left_inj, mul_neg] at h2
    exact h2.symm

/-- The zoomed coordinates move at the extremum. -/
theorem deriv_zoomPos_ne (σ : ExtSimplex l → ℝ) (s : ExtSimplex l) :
    _root_.deriv (A.zoomPos σ s) 0 ≠ 0 := by
  rw [(A.hasDerivAt_zoomPos σ s 0).deriv, mul_zero]
  exact A.deriv_pos_ne s

/-- **An arc zoomed at its extremum.** -/
def zoom {σ : ExtSimplex l → ℝ} (hσ : ExtSimplex.IsSmooth σ) : Arc K c up l where
  __ := A
  pos := A.zoomPos σ
  smooth_pos := A.smooth_zoomPos hσ
  pos_ne s _ hv := A.zoomPos_ne σ s hv
  deriv_pos_ne := A.deriv_zoomPos_ne σ

end Arc

end TangleGeneral.Generation
