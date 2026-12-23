import Canon.Published.Hyperbolic.AxisDistance
import Canon.Lemmas.Links.Hyperbolic.AxisDistance
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Tests for the distance to the vertical axis

The vertical axis is a geodesic line whose two ends go to `0` and to `∞`. The distance `r` from it
vanishes on the axis alone, is preserved by the dilations, and has the hyperbolic cosine `|x| / xₙ`.
In cylindrical coordinates the distance of two points is given by the law of cosines.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperbolic.HalfSpaceModel
open Filter Topology

namespace Published.Hyperbolic

namespace AxisDistanceSanity

variable {n : ℕ}

/-- The vertical axis is a geodesic line, the image of the real line under an isometric embedding,
and its ends go to the point `0` of the boundary and to `∞`. -/
theorem exists_isometry_range_eq_verticalAxis (n : ℕ) :
    ∃ γ : ℝ → HalfSpaceModel n, Isometry γ ∧ Set.range γ = verticalAxis n ∧
      Tendsto (fun s => (γ s).1) atBot (𝓝 0) ∧ Tendsto (fun s => (γ s).height) atTop atTop := by
  have h1 (t : ℝ) (ht : 0 < t) : (axisPoint n t ht).height = t := by simp [height, axisPoint]
  have h2 (t : ℝ) (ht : 0 < t) : ‖(axisPoint n t ht).1‖ = t := by
    rw [axisPoint, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht]
  refine ⟨fun s => axisPoint n (Real.exp s) (Real.exp_pos s), Isometry.of_dist_eq fun s t => ?_,
    Set.eq_of_subset_of_subset ?_ fun x hx => ⟨Real.log x.height, ?_⟩, ?_, ?_⟩
  · refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [cosh_dist_axisPoint, h1, h2, Real.dist_eq, Real.cosh_abs, Real.cosh_eq, neg_sub,
      Real.exp_sub, Real.exp_sub]
    field_simp
  · rintro _ ⟨s, rfl⟩
    exact axisPoint_mem_verticalAxis _ _
  · refine Eq.trans (Subtype.ext ?_) (eq_axisPoint hx).symm
    exact congrArg (EuclideanSpace.single (Fin.last n)) (Real.exp_log x.2)
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [h2]
    exact Real.tendsto_exp_atBot
  · simp only [h1]
    exact Real.tendsto_exp_atTop

/-- The hyperbolic cosine of the distance from `x` to the vertical axis is `|x| / xₙ`. -/
theorem cosh_axisDist_eq (x : HalfSpaceModel n) : Real.cosh (axisDist x) = ‖x.1‖ / x.height :=
  cosh_axisDist x

/-- The point `(3, 4)` of the upper half-plane is at distance `log 2` from the vertical axis. -/
theorem axisDist_three_four : axisDist (⟨!₂[3, 4], four_pos⟩ : HalfSpaceModel 1) = Real.log 2 := by
  refine Real.cosh_strictMonoOn.injOn (axisDist_nonneg _) (Real.log_nonneg one_le_two) ?_
  have h : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity) (by simp)]
    simp
    norm_num
  refine (cosh_axisDist _).trans ((congrArg₂ (· / ·) h rfl).trans ?_)
  rw [Real.cosh_log two_pos]
  change (5 : ℝ) / 4 = _
  norm_num

/-- The distance to the vertical axis vanishes exactly on the axis. -/
theorem axisDist_eq_zero_iff (x : HalfSpaceModel n) : axisDist x = 0 ↔ x ∈ verticalAxis n := by
  constructor
  · intro h
    rw [axisDist_eq_dist, dist_eq_zero] at h
    rw [h]
    exact axisPoint_mem_verticalAxis _ _
  · exact fun h => Metric.infDist_zero_of_mem h

/-- The dilations `x ↦ c x` preserve the distance to the vertical axis. -/
theorem axisDist_dilation (c : ℝ) (hc : 0 < c) (x : HalfSpaceModel n) :
    axisDist (dilation c hc x) = axisDist x := by
  refine Real.cosh_strictMonoOn.injOn (axisDist_nonneg _) (axisDist_nonneg _) ?_
  rw [cosh_axisDist, cosh_axisDist]
  change ‖c • x.1‖ / (c * x.height) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- The distance of two points in cylindrical coordinates. Let `r` and `r'` be the distances of `x`
and `y` from the vertical axis, `ζ = log |x|` and `ζ' = log |y|` the positions of their feet on the
axis and `θ` the angle between their horizontal parts. Then
`cosh d(x, y) = cosh (ζ - ζ') cosh r cosh r' - cos θ sinh r sinh r'`. -/
theorem cosh_dist_eq_cylindrical (x y : HalfSpaceModel n) :
    Real.cosh (dist x y) = Real.cosh (Real.log ‖x.1‖ - Real.log ‖y.1‖) *
      Real.cosh (axisDist x) * Real.cosh (axisDist y) -
        Real.cos (InnerProductGeometry.angle
          (WithLp.toLp 2 fun i : Fin n => x.1 i.castSucc : EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 fun i : Fin n => y.1 i.castSucc)) *
        Real.sinh (axisDist x) * Real.sinh (axisDist y) := by
  -- the horizontal part of a point, its norm and the hyperbolic sine of the distance
  set h : HalfSpaceModel n → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 fun i : Fin n => x.1 i.castSucc
  have hnorm (x : HalfSpaceModel n) : ‖x.1‖ ^ 2 = ‖h x‖ ^ 2 + x.height ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    rfl
  have hsinh (x : HalfSpaceModel n) : Real.sinh (axisDist x) = ‖h x‖ / x.height := by
    have hx : 0 < x.height := x.2
    refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.2 (axisDist_nonneg x)) (by positivity)).1 ?_
    rw [Real.sinh_sq, cosh_axisDist, div_pow, div_pow, hnorm]
    field_simp
    ring
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hx' := norm_pos x
  have hy' := norm_pos y
  have hsub : ‖x.1 - y.1‖ ^ 2 = ‖x.1‖ ^ 2 + ‖y.1‖ ^ 2 -
      2 * (inner ℝ (h x) (h y) + x.height * y.height) := by
    rw [norm_sub_sq_real, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, height, h]
    ring
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (h x) (h y)
  rw [hsinh, hsinh, cosh_axisDist, cosh_axisDist, cosh_dist, hsub, ← hcos, Real.cosh_eq, neg_sub,
    Real.exp_sub, Real.exp_sub, Real.exp_log hx', Real.exp_log hy']
  field_simp
  ring

end AxisDistanceSanity

end Published.Hyperbolic

end
