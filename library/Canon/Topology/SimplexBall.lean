import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The radial map from the standard simplex onto the closed unit ball

The standard `n`-simplex, a subset of `ℝ^(n+1)`, is mapped onto the closed unit ball of `ℝ^n`
(for the supremum norm, the ball used by Mathlib's CW complexes) by an explicit continuous map:
an affine chart centred at the barycentre, followed by a rescaling along the rays from the
origin. It is used to regard a characteristic map of an `n`-cell as a singular `n`-simplex.

## Main definitions

* `stdSimplex.barycentricChart n`: the affine chart of the `n`-simplex centred at its barycentre.
* `stdSimplex.chartRegion n`: the image of that chart, a simplex in `ℝ^n` around the origin.
* `stdSimplex.toClosedBall n`: the radial map from the `n`-simplex to the closed unit ball.
-/

open Set Metric

namespace stdSimplex

/-- The affine chart of the standard `n`-simplex centred at its barycentre: it forgets the
coordinate of index `0` and subtracts `1 / (n + 1)` from the remaining `n` coordinates. -/
noncomputable def barycentricChart (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) : Fin n → ℝ :=
  fun i => x.1 i.succ - ((n : ℝ) + 1)⁻¹

/-- The image of the standard `n`-simplex under its barycentric chart: the simplex in `ℝ^n`
cut out by `y_i ≥ -1/(n+1)` and `∑ y_i ≤ 1/(n+1)`, which contains the origin in its interior. -/
def chartRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, -((n : ℝ) + 1)⁻¹ ≤ y i) ∧ ∑ i, y i ≤ ((n : ℝ) + 1)⁻¹}

/-- The region `chartRegion n` is convex. -/
theorem convex_chartRegion (n : ℕ) : Convex ℝ (chartRegion n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := mul_nonneg ha (sub_nonneg.mpr (hx.1 i))
    have h2 := mul_nonneg hb (sub_nonneg.mpr (hy.1 i))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize ((n : ℝ) + 1)⁻¹ = c at *
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_nonneg ha (sub_nonneg.mpr hx.2)
    have h2 := mul_nonneg hb (sub_nonneg.mpr hy.2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    generalize ((n : ℝ) + 1)⁻¹ = c at *
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

/-- The region `chartRegion n` is a neighbourhood of the origin. -/
theorem chartRegion_mem_nhds (n : ℕ) : chartRegion n ∈ nhds (0 : Fin n → ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn
  have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnc : (n : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    have h1 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    nlinarith
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := by positivity
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 hpos) ?_
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  have hy' : ∀ i, |y i| ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := fun i =>
    (Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans hy
  refine ⟨fun i => ?_, ?_⟩
  · have := (abs_le.mp (hy' i)).1
    nlinarith
  · calc ∑ i, y i ≤ ∑ _i : Fin n, ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum fun i _ => (abs_le.mp (hy' i)).2
      _ = (n : ℝ) * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹) := by simp
      _ ≤ ((n : ℝ) + 1)⁻¹ := by nlinarith

/-- The barycentric chart takes its values in `chartRegion n`. -/
theorem barycentricChart_mem (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    barycentricChart n x ∈ chartRegion n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · have := x.2.1 i.succ
    unfold barycentricChart
    linarith
  · have h1 := x.2.2
    rw [Fin.sum_univ_succ] at h1
    have h0 := x.2.1 0
    unfold barycentricChart
    rw [Finset.sum_sub_distrib]
    have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith

/-- The barycentric chart is continuous. -/
theorem continuous_barycentricChart (n : ℕ) : Continuous (barycentricChart n) := by
  unfold barycentricChart
  refine continuous_pi fun i => ?_
  exact ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const

/-- The radial map from the standard `n`-simplex onto the closed unit ball of `ℝ^n` (for the
supremum norm): the barycentric chart followed by the rescaling along rays from the origin that
takes the image simplex to the ball. It sends the barycentre to the centre and the boundary of
the simplex to the unit sphere. -/
noncomputable def toClosedBall (n : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), closedBall (0 : Fin n → ℝ) 1) where
  toFun x :=
    ⟨gaugeRescale (chartRegion n) (closedBall (0 : Fin n → ℝ) 1) (barycentricChart n x), by
      have h1 : gauge (closedBall (0 : Fin n → ℝ) 1) (gaugeRescale (chartRegion n)
          (closedBall (0 : Fin n → ℝ) 1) (barycentricChart n x)) ≤ 1 :=
        (gauge_gaugeRescale_le _ _ _).trans (gauge_le_one_of_mem (barycentricChart_mem n x))
      rw [gauge_closedBall zero_le_one, div_one] at h1
      exact mem_closedBall_zero_iff.mpr h1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_gaugeRescale (convex_chartRegion n) (chartRegion_mem_nhds n)
      (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
      (NormedSpace.isVonNBounded_closedBall ℝ _ 1)).comp (continuous_barycentricChart n)

end stdSimplex
