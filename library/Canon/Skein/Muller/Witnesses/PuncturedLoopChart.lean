/-
A chart of the punctured disc at its marked point, in which the loop around the puncture is two
straight segments.
-/
import Canon.Lemmas.Skein.Cut.CrossSlide
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Skein.Muller.Witnesses.PuncturedLoop

/-!
# A chart at the marked point of the punctured disc

In polar coordinates around the centre the loop of `Skein.PuncturedLoop.loop` leaves the marked
point `(-1, 0)` at the parameter `t` with the depth `t (1 - t) / 2` and the angle `2 π t`.  The
chart `Skein.PuncturedLoop.chart` of the punctured disc at the marked point takes `x₀ / 16` as
this parameter and `-π x₁ / 8` as the angle, so that the two ends of the loop leave it along the
lines `x₁ = ∓ x₀`, the start along `x₁ = -x₀`.

## Main definitions and statements

* `Skein.PuncturedLoop.polarPoint τ θ`: the point of the punctured disc with the depth of the
  parameter `τ` and the angle `θ`.
* `Skein.PuncturedLoop.chart`, `Skein.PuncturedLoop.isOrientedHalfDisc_chart`: the chart is an
  orientation-preserving chart at the boundary.
* `Skein.PuncturedLoop.eq_of_chart_eq`: it is injective on strips of width less than `16`.
-/

open scoped Manifold ContDiff Topology
open Manifold Set Real

noncomputable section

namespace Skein

namespace PuncturedLoop

open Surface Surface.FoldedDisc HalfPlaneBand
open Skein.MarkedDisc (clamp clamp_mem clamp_of_mem)

/-- The point of the plane at the distance `MarkedLoop.rad τ` from the centre and at the angle
`θ`. -/
def polarCurve (τ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[MarkedLoop.rad τ * cos θ, MarkedLoop.rad τ * sin θ]

/-- The norm of a point in polar coordinates. -/
theorem norm_polarCurve (τ θ : ℝ) : ‖polarCurve τ θ‖ = MarkedLoop.rad τ := by
  have h : ‖polarCurve τ θ‖ ^ 2 = MarkedLoop.rad τ ^ 2 := by
    rw [MarkedDisc.norm_sq_eq]
    show (MarkedLoop.rad τ * cos θ) ^ 2 + (MarkedLoop.rad τ * sin θ) ^ 2 = _
    linear_combination MarkedLoop.rad τ ^ 2 * cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (MarkedLoop.rad_pos τ).le).1 h

/-- The point of the punctured disc with the depth of the parameter `τ`, brought into `[0, 1]`,
and the angle `θ`. -/
def polarPoint (τ θ : ℝ) : punctured :=
  ⟨ClosedBall.mk (polarCurve (clamp τ) θ)
      ((norm_polarCurve _ _).trans_le (MarkedLoop.rad_le_one (clamp_mem τ))), fun h => by
    have hn : ‖polarCurve (clamp τ) θ‖ ^ 2 = 0 := by
      rw [MarkedDisc.norm_sq_eq]
      have h0 : polarCurve (clamp τ) θ 0 = 0 := h.1
      have h1 : polarCurve (clamp τ) θ 1 = 0 := h.2
      rw [h0, h1]
      ring
    rw [norm_polarCurve] at hn
    exact (MarkedLoop.rad_pos _).ne' (pow_eq_zero_iff two_ne_zero |>.1 hn)⟩

/-- The point of the plane under a point in polar coordinates. -/
theorem polarPoint_val {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    (polarPoint τ θ : ClosedBall 2).val = polarCurve τ θ := by
  rw [polarPoint, ClosedBall.val_mk, clamp_of_mem hτ]

/-- The loop in polar coordinates. -/
theorem loop_eq_polarPoint (t : ℝ) :
    loop t = polarPoint t (MarkedLoop.phase (clamp t)) :=
  rfl

/-- The distance from the centre is symmetric about the parameter `1 / 2`. -/
theorem rad_one_sub (t : ℝ) : MarkedLoop.rad (1 - t) = MarkedLoop.rad t := by
  unfold MarkedLoop.rad
  ring

/-- Two parameters with one distance from the centre are equal or symmetric. -/
theorem eq_or_eq_of_rad_eq {t t' : ℝ} (h : MarkedLoop.rad t = MarkedLoop.rad t') :
    t = t' ∨ t' = 1 - t := by
  unfold MarkedLoop.rad at h
  have : (t - t') * (t + t' - 1) = 0 := by linear_combination 2 * h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- A point in polar coordinates does not see whole turns of the angle. -/
theorem polarPoint_add_two_pi (τ θ : ℝ) : polarPoint τ (θ + 2 * π) = polarPoint τ θ :=
  Subtype.ext (ClosedBall.ext (by simp [polarPoint, polarCurve]))

/-- Two points in polar coordinates are equal only with one distance from the centre and angles
which differ by whole turns. -/
theorem of_polarPoint_eq {τ τ' θ θ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (h : polarPoint τ θ = polarPoint τ' θ') :
    MarkedLoop.rad τ = MarkedLoop.rad τ' ∧ ∃ k : ℤ, θ - θ' = 2 * π * k := by
  have hv : polarCurve τ θ = polarCurve τ' θ' := by
    rw [← polarPoint_val hτ, ← polarPoint_val hτ', h]
  have hr : MarkedLoop.rad τ = MarkedLoop.rad τ' := by
    rw [← norm_polarCurve τ θ, hv, norm_polarCurve]
  have h0 : MarkedLoop.rad τ * cos θ = MarkedLoop.rad τ' * cos θ' :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hv
  have h1 : MarkedLoop.rad τ * sin θ = MarkedLoop.rad τ' * sin θ' :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hv
  rw [hr] at h0 h1
  exact ⟨hr, Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ (MarkedLoop.rad_pos τ').ne' h0)
    (mul_left_cancel₀ (MarkedLoop.rad_pos τ').ne' h1))⟩

/-- A point in polar coordinates is on the boundary circle exactly at the parameters `0`
and `1`. -/
theorem polarPoint_mem_boundary_iff {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    polarPoint τ θ ∈ (𝓡∂ 2).boundary punctured ↔ τ = 0 ∨ τ = 1 := by
  change (polarPoint τ θ : ClosedBall 2) ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ _
  rw [ClosedBall.boundary_eq]
  change ‖(polarPoint τ θ : ClosedBall 2).val‖ = 1 ↔ _
  rw [polarPoint_val hτ, norm_polarCurve]
  unfold MarkedLoop.rad
  constructor
  · intro h
    rcases mul_eq_zero.1 (show τ * (1 - τ) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-! ### The chart -/

/-- The parameter at the first coordinate `x₀` of the chart: `x₀ / 16` as long as `x₀ ≤ 4`,
compressed so that it stays below `1 / 3`. -/
def chartParam (x : ℝ) : ℝ :=
  scaledCompress 0 (1 / 12) 1 (x / 16)

/-- The parameter is `x₀ / 16` as long as `|x₀| ≤ 4`. -/
theorem chartParam_eq {x : ℝ} (hx : |x| ≤ 4) : chartParam x = x / 16 :=
  scaledCompress_of_abs_le (by norm_num) one_pos (by
    rw [sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith)

/-- The parameter increases strictly. -/
theorem strictMono_chartParam : StrictMono chartParam :=
  (strictMono_of_deriv_pos fun t => deriv_scaledCompress_pos (by norm_num) one_pos t).comp
    fun _ _ h => div_lt_div_of_pos_right h (by norm_num)

/-- The parameter of a point of the half-plane lies in `[0, 1/3)`. -/
theorem chartParam_mem {x : ℝ} (hx : 0 ≤ x) : chartParam x ∈ Ico (0 : ℝ) (1 / 3) := by
  have h0 : chartParam 0 = 0 := (chartParam_eq (by norm_num)).trans (zero_div _)
  refine ⟨h0 ▸ strictMono_chartParam.monotone hx, ?_⟩
  have h := (abs_lt.1 (abs_scaledCompress_sub_lt (m := 0) (w := 1 / 12) (ε := 1) (by norm_num)
    one_pos (x / 16))).2
  unfold chartParam
  linarith

/-- The parameter is in `[0, 1]`. -/
theorem chartParam_mem_Icc {x : ℝ} (hx : 0 ≤ x) : chartParam x ∈ Icc (0 : ℝ) 1 :=
  ⟨(chartParam_mem hx).1, (chartParam_mem hx).2.le.trans (by norm_num)⟩

/-- The chart of the punctured disc at the marked point. -/
def chart (x : EuclideanHalfSpace 2) : punctured :=
  polarPoint (chartParam (x.1 0)) (-π - π / 8 * x.1 1)

/-- The chart read in the plane. -/
def chartPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[MarkedLoop.rad (chartParam (z 0)) * cos (-π - π / 8 * z 1),
    MarkedLoop.rad (chartParam (z 0)) * sin (-π - π / 8 * z 1)]

/-- The point of the plane under a point of the chart. -/
theorem chart_val (x : EuclideanHalfSpace 2) : (chart x : ClosedBall 2).val = chartPlane x.val :=
  polarPoint_val (chartParam_mem_Icc x.2) _

/-- The parameter is smooth. -/
theorem contDiff_chartParam : ContDiff ℝ ∞ chartParam :=
  (contDiff_scaledCompress _ _ _).comp (contDiff_id.div_const 16)

/-- The distance from the centre is smooth. -/
theorem contDiff_rad : ContDiff ℝ ∞ MarkedLoop.rad :=
  contDiff_const.sub ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const 2)

/-- The chart is smooth. -/
theorem contMDiff_chart : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ chart := by
  intro x
  rw [ContMDiffAt, ← ContMDiffWithinAt.subtypeVal_comp_iff]
  have hp : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      MarkedLoop.rad (chartParam (z 0)) :=
    contDiff_rad.comp (contDiff_chartParam.comp (by fun_prop))
  have hF : ContDiff ℝ ∞ chartPlane := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        MarkedLoop.rad (chartParam (z 0)) * cos (-π - π / 8 * z 1)
      fun_prop
    · show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        MarkedLoop.rad (chartParam (z 0)) * sin (-π - π / 8 * z 1)
      fun_prop
  exact ClosedBall.contMDiffOn_of_val
    (((hF.contMDiff.comp (HalfPlanes.contMDiff_incl 2)).congr chart_val).contMDiffOn (s := univ))
    x (mem_univ x)

/-- The chart preserves the orientations. -/
theorem preserves_chart : halfPlaneOrientation.Preserves
    ((ClosedBall.orientation 2).restrictOpens punctured) chart := by
  intro x
  have hsub : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : punctured → ClosedBall 2) (chart x) :=
    (contMDiff_subtype_val (n := 1) (chart x)).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (fun y : punctured => (y : ClosedBall 2).val)
      (chart x) :=
    ((ClosedBall.contMDiff_val ((chart x : punctured) : ClosedBall 2)).mdifferentiableAt
      (by simp)).comp _ hsub
  have hgp : ((ClosedBall.orientation 2).restrictOpens punctured).PreservesAt
      (Orientation.euclidean 2) (fun y : punctured => (y : ClosedBall 2).val) (chart x) :=
    (ClosedBall.preserves_val _).comp
      ((ClosedBall.orientation 2).restrictOpens_preserves punctured (chart x))
      ((ClosedBall.contMDiff_val ((chart x : punctured) : ClosedBall 2)).mdifferentiableAt
        (by simp)) hsub
  refine Orientation.PreservesAt.of_comp_left hgp ?_ hg
    ((contMDiff_chart x).mdifferentiableAt (by simp))
  have he : (fun y : punctured => (y : ClosedBall 2).val) ∘ chart = chartPlane ∘ Subtype.val :=
    funext chart_val
  rw [he]
  set z := x.val
  set θ := -π - π / 8 * z 1
  set R' := (chartParam (z 0) - 1 / 2) * deriv chartParam (z 0) with hR'
  have hR : HasDerivAt (MarkedLoop.rad ∘ chartParam) R' (z 0) :=
    (MarkedLoop.hasDerivAt_rad _).comp (z 0)
      ((contDiff_chartParam.differentiable (by simp)) _).hasDerivAt
  have hR0 : R' < 0 := by
    refine mul_neg_of_neg_of_pos (by linarith [(chartParam_mem x.2).2]) ?_
    have h := (hasDerivAt_scaledCompress (m := 0) (w := 1 / 12) (ε := 1) (by norm_num)
      (z 0 / 16)).comp (z 0) ((hasDerivAt_id (z 0)).div_const 16)
    rw [show deriv chartParam (z 0) = _ from h.deriv]
    exact mul_pos (deriv_compressLine_pos one_pos _) (by norm_num)
  have hRd := hR.comp_hasFDerivAt z (DiscTriangle.hasFDerivAt_coord z 0)
  have hθ := ((DiscTriangle.hasFDerivAt_coord z 1).const_mul (π / 8)).const_sub (-π)
  obtain ⟨X', hX, hX0, hX1⟩ : ∃ X' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun w => chartPlane w 0) X' z ∧
      X' (EuclideanSpace.single 0 1) = R' * cos θ ∧
      X' (EuclideanSpace.single 1 1) = MarkedLoop.rad (chartParam (z 0)) * (π / 8 * sin θ) := by
    refine ⟨_, hRd.mul hθ.cos, ?_, ?_⟩ <;> simp [θ, mul_comm]
  obtain ⟨Y', hY, hY0, hY1⟩ : ∃ Y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun w => chartPlane w 1) Y' z ∧
      Y' (EuclideanSpace.single 0 1) = R' * sin θ ∧
      Y' (EuclideanSpace.single 1 1) = -(MarkedLoop.rad (chartParam (z 0)) * (π / 8 * cos θ)) := by
    refine ⟨_, hRd.mul hθ.sin, ?_, ?_⟩ <;> simp [θ, mul_comm]
  have hD : HasFDerivAt chartPlane (planeMap X' Y') z := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hX.hasFDerivWithinAt
    · exact hY.hasFDerivWithinAt
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (chartPlane ∘ HalfPlanes.incl 2) x
      ((planeMap X' Y').comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    HasMFDerivAt.comp x hD.hasMFDerivAt (HalfPlanes.hasMFDerivAt_incl 2 x)
  refine Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (h1.mfderiv.trans (ContinuousLinearMap.comp_id _)) ?_
  rw [HalfPlaneMoebius.det_planeMap, hX0, hX1, hY0, hY1]
  have hcs := cos_sq_add_sin_sq θ
  have hρ := MarkedLoop.rad_pos (chartParam (z 0))
  have hπ := pi_pos
  calc (0 : ℝ) < -R' * MarkedLoop.rad (chartParam (z 0)) * (π / 8) * (cos θ ^ 2 + sin θ ^ 2) := by
        rw [hcs, mul_one]
        exact mul_pos (mul_pos (neg_pos.2 hR0) hρ) (by positivity)
    _ = _ := by ring

/-- Two points with one image under the chart have one first coordinate, and the second
coordinates differ by a multiple of `16`. -/
theorem eq_of_chart_eq {x y : EuclideanHalfSpace 2} (h : chart x = chart y) :
    x.1 0 = y.1 0 ∧ (|x.1 1 - y.1 1| < 16 → x = y) := by
  obtain ⟨hr, k, hk⟩ := of_polarPoint_eq (chartParam_mem_Icc x.2) (chartParam_mem_Icc y.2) h
  have h0 : x.1 0 = y.1 0 := by
    rcases eq_or_eq_of_rad_eq hr with e | e
    · exact strictMono_chartParam.injective e
    · linarith [(chartParam_mem x.2).2, (chartParam_mem y.2).2]
  refine ⟨h0, fun hlt => PuncturedHalfPlane.ext_val h0 ?_⟩
  have hk' : x.1 1 - y.1 1 = -16 * k := by
    refine mul_left_cancel₀ (show (π / 8 : ℝ) ≠ 0 by positivity) ?_
    linear_combination -hk
  rw [hk', abs_mul] at hlt
  norm_num at hlt
  have : |k| < 1 := by exact_mod_cast (show |(k : ℝ)| < 1 by linarith)
  rw [Int.abs_lt_one_iff.1 this] at hk'
  simpa [sub_eq_zero] using hk'

/-- The chart is an orientation-preserving chart at the boundary. -/
theorem isOrientedHalfDisc_chart :
    IsOrientedHalfDisc ((ClosedBall.orientation 2).restrictOpens punctured) chart := by
  refine ⟨contMDiff_chart, preserves_chart, fun x hx y hy h => (eq_of_chart_eq h).2 ?_, fun x => ?_⟩
  · have h1 : |x.1 1| ≤ 3 := hx 1
    have h2 : |y.1 1| ≤ 3 := hy 1
    exact (abs_sub _ _).trans_lt (by linarith)
  · have hm := chartParam_mem x.2
    refine (polarPoint_mem_boundary_iff (chartParam_mem_Icc x.2) _).trans ⟨?_, fun h => Or.inl ?_⟩
    · rintro (h | h)
      · refine strictMono_chartParam.injective (h.trans ?_)
        rw [chartParam_eq (by norm_num), zero_div]
      · linarith [hm.2]
    · rw [h, chartParam_eq (by norm_num), zero_div]

end PuncturedLoop

end Skein
