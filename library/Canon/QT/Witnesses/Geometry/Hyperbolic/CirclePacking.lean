import Canon.Geometry.Hyperbolic.CirclePacking
import Canon.Geometry.Hyperbolic.CirclePacking.Sanity


noncomputable section

open scoped MatrixGroups UpperHalfPlane
open Topology UpperHalfSpace UpperHalfSpace.Sanity

namespace QT.Witnesses.Geometry.Hyperbolic.CirclePacking

def coneRadius : Fin 2 → ℝ := ![1, 2]

theorem coneRadius_pos (i : Fin 2) : 0 < coneRadius i := by
  fin_cases i <;> norm_num [coneRadius]

theorem sphere_subset_compl_zero' {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : ℂ) r ⊆ ({0} : Set ℂ)ᶜ := fun z hz h => by
  rw [Set.mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hz
  exact hr.ne hz

theorem coneChart_mem_sphere_sq_iff (u : ℂˣ) {r : ℝ} (hr : 0 ≤ r) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.sphere (0 : ℂ) (r ^ 2) ↔ (y : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
  rw [coneChart_apply, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_pow,
    pow_left_inj₀ (norm_nonneg _) hr two_ne_zero]

theorem coneChart_mem_ball_sq_iff (u : ℂˣ) {r : ℝ} (hr : 0 ≤ r) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.ball (0 : ℂ) (r ^ 2) ↔ (y : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [coneChart_apply, mem_ball_zero_iff, mem_ball_zero_iff, norm_pow,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

def conePlaneTwoCircles :
    CirclePatternManifold (Multiplicative ℂ) ℂ ℂ (Fin 2) translationHom
      horosphericalCoordinates where
  equivariant := conePlaneManifold.equivariant
  traceEnd := Filter.atBot
  traceEnd_eq := Or.inr rfl
  trace := id
  tendsto_trace := tendsto_horosphericalCoordinates_atBot
  singular := {0}
  isClosed_singular := isClosed_singleton
  discreteTopology_singular := discreteTopology_of_subsingleton
  surface := conePlaneManifold.surface
  hyperbolic := conePlaneManifold.hyperbolic
  isLocallyProduct := conePlaneManifold.isLocallyProduct
  circle i := Subtype.val ⁻¹' Metric.sphere 0 (coneRadius i)
  circleRadius i := coneRadius i ^ 2
  circleRadius_pos i := pow_pos (coneRadius_pos i) 2
  isCompact_circle i := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_sphere 0 _)
    (by rw [Subtype.range_coe]; exact sphere_subset_compl_zero' (coneRadius_pos i))
  isConnected_circle i := by
    refine ⟨⟨⟨(coneRadius i : ℂ), by
      show (coneRadius i : ℂ) ≠ 0; exact_mod_cast (coneRadius_pos i).ne'⟩, by
      simp [Complex.norm_real, abs_of_pos (coneRadius_pos i)]⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (sphere_subset_compl_zero' (coneRadius_pos i))]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
      (coneRadius_pos i).le).2
  disc i := Subtype.val ⁻¹' Metric.ball 0 (coneRadius i)
  isOpen_disc _ := Metric.isOpen_ball.preimage continuous_subtype_val
  frontier_disc i := by
    rw [← isOpen_compl_singleton.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, frontier_ball 0 (coneRadius_pos i).ne']
  isLocallyCircle i x _ := by
    obtain ⟨u, hu⟩ := exists_mem_coneChart_source x
    exact ⟨_, ⟨u, rfl⟩, hu, 0, Filter.Eventually.of_forall fun y =>
      ⟨(coneChart_mem_sphere_sq_iff u (coneRadius_pos i).le y).symm,
        (coneChart_mem_ball_sq_iff u (coneRadius_pos i).le y).symm⟩⟩

theorem conePlaneTwoCircles_circle_ne :
    conePlaneTwoCircles.circle 0 ≠ conePlaneTwoCircles.circle 1 := by
  intro h
  have hx : (⟨1, one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ) ∈ conePlaneTwoCircles.circle 0 := by
    show (1 : ℂ) ∈ Metric.sphere 0 (coneRadius 0)
    simp [coneRadius]
  rw [h] at hx
  change (1 : ℂ) ∈ Metric.sphere 0 (coneRadius 1) at hx
  norm_num [coneRadius] at hx

end QT.Witnesses.Geometry.Hyperbolic.CirclePacking
