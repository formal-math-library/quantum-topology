import Canon.Geometry.Metric.CATZero
import Canon.Lemmas.Links2.Metric.Geodesic
import Canon.Published.Geometry.GeodesicSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Geodesic spaces: examples and first properties
-/

namespace Published.Geometry.GeodesicSpaceSanity

open Set Topology

/-- In a geodesic the distances are the differences of the parameters. -/
theorem dist_of_isGeodesic {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ} {x y : X}
    (h : EMetric.IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ s) (γ t) = |s - t| := by
  rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _), ← edist_dist]
  exact h.2.2.2 s hs t ht

/-- A metric space is geodesic exactly when any two of its points are joined by a curve on the unit
interval of constant speed, the speed being their distance. -/
theorem isGeodesicSpace_iff_exists_constant_speed {X : Type*} [MetricSpace X] :
    IsGeodesicSpace X ↔ ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (c s) (c t) = |s - t| * dist x y := by
  constructor
  · intro h x y
    obtain ⟨γ, L, hγ⟩ := h x y
    have hL : dist x y = L := by
      have h1 := dist_of_isGeodesic hγ (left_mem_Icc.2 hγ.1) (right_mem_Icc.2 hγ.1)
      rwa [hγ.2.1, hγ.2.2.1, zero_sub, abs_neg, abs_of_nonneg hγ.1] at h1
    refine ⟨fun t => γ (t * L), by simpa using hγ.2.1, by simpa using hγ.2.2.1,
      fun s hs t ht => ?_⟩
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r * L ∈ Icc 0 L := fun r hr =>
      ⟨mul_nonneg hr.1 hγ.1, mul_le_of_le_one_left hγ.1 hr.2⟩
    rw [dist_of_isGeodesic hγ (hmem s hs) (hmem t ht), ← sub_mul, abs_mul, abs_of_nonneg hγ.1, hL]
  · intro h x y
    obtain ⟨c, h0, h1, hc⟩ := h x y
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hD | hD
    · have hxy : x = y := dist_eq_zero.1 hD.symm
      subst hxy
      refine ⟨fun _ => x, 0, le_rfl, rfl, rfl, fun s hs t ht => ?_⟩
      rw [Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · have hmem : ∀ r ∈ Icc (0 : ℝ) (dist x y), r / dist x y ∈ Icc (0 : ℝ) 1 := fun r hr =>
        ⟨div_nonneg hr.1 hD.le, (div_le_one hD).2 hr.2⟩
      refine ⟨fun t => c (t / dist x y), dist x y, hD.le, by simpa using h0,
        by simpa [div_self hD.ne'] using h1, fun s hs t ht => ?_⟩
      rw [edist_dist, hc _ (hmem s hs) _ (hmem t ht), ← sub_div, abs_div, abs_of_pos hD,
        div_mul_cancel₀ _ hD.ne']

/-- A metric space is geodesic exactly when any two of its points are joined by a geodesic path. -/
theorem isGeodesicSpace_iff_exists_isGeodesicPath {X : Type*} [MetricSpace X] :
    IsGeodesicSpace X ↔ ∀ x y : X, ∃ γ : Path x y, Published2.Metric.IsGeodesicPath γ := by
  rw [isGeodesicSpace_iff_exists_constant_speed]
  refine forall₂_congr fun x y => ⟨fun ⟨c, hc⟩ => ?_, fun ⟨γ, hγ⟩ => ⟨γ.extend, ?_⟩⟩
  · exact (Published2.Metric.exists_isGeodesicPath_iff.2 hc).imp fun _ => And.right
  · exact Published2.Metric.exists_isGeodesicPath_iff.1
      ⟨γ, fun t => (γ.extend_extends' t).symm, hγ⟩

/-- Normed spaces over the reals are geodesic. -/
theorem isGeodesicSpace_of_normedSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsGeodesicSpace V := by
  refine isGeodesicSpace_iff_exists_constant_speed.2 fun x y =>
    ⟨fun t => x + t • (y - x), by simp, by simp, fun s _ t _ => ?_⟩
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, dist_comm x y,
    dist_eq_norm]

/-- The unit circle in the plane, with the distances of the plane, is path-connected but not
geodesic: a geodesic from `1` to `-1` would have to pass through `0`. -/
theorem not_isGeodesicSpace_circle :
    IsPathConnected (Metric.sphere (0 : ℂ) 1) ∧ ¬ IsGeodesicSpace (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one,
    fun h => ?_⟩
  obtain ⟨c, h0, h1, hc⟩ := isGeodesicSpace_iff_exists_constant_speed.1 h
    ⟨1, by simp⟩ ⟨-1, by simp⟩
  have hd : dist (1 : ℂ) (-1) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_two]
  have e0 := hc 0 (by simp) (1 / 2) (by norm_num)
  have e1 := hc (1 / 2) (by norm_num) 1 (by simp)
  rw [h0, Subtype.dist_eq, Subtype.dist_eq, hd, dist_comm, dist_eq_norm] at e0
  rw [h1, Subtype.dist_eq, Subtype.dist_eq, hd, dist_eq_norm, sub_neg_eq_add] at e1
  have e2 : ‖(c (1 / 2) : ℂ)‖ = 1 := by simp
  have e3 := parallelogram_law_with_norm ℝ (c (1 / 2) : ℂ) 1
  norm_num at e0 e1
  rw [e0, e1, e2] at e3
  norm_num at e3

/-- A nonempty geodesic metric space is path-connected. -/
theorem pathConnectedSpace_of_isGeodesicSpace {X : Type*} [MetricSpace X] [Nonempty X]
    (h : IsGeodesicSpace X) : PathConnectedSpace X := by
  refine ⟨‹_›, fun x y => ?_⟩
  obtain ⟨c, h0, h1, hc⟩ := isGeodesicSpace_iff_exists_constant_speed.1 h x y
  refine (JoinedIn.ofLine (F := univ) (f := c) ?_ h0 h1 (subset_univ _)).joined
  refine LipschitzOnWith.continuousOn (K := (dist x y).toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_)
  rw [hc s hs t ht, Real.coe_toNNReal _ dist_nonneg, Real.dist_eq, mul_comm]

/-- In a geodesic space distances are finite, and distinct points have positive distance. -/
theorem edist_pos_and_ne_top {X : Type*} [PseudoEMetricSpace X] (h : IsGeodesicSpace X) {x y : X}
    (hxy : x ≠ y) : 0 < edist x y ∧ edist x y ≠ ⊤ := by
  obtain ⟨γ, L, hL, h0, h1, hγ⟩ := h x y
  have h2 := hγ 0 (left_mem_Icc.2 hL) L (right_mem_Icc.2 hL)
  rw [h0, h1, zero_sub, abs_neg, abs_of_nonneg hL] at h2
  rw [h2]
  refine ⟨ENNReal.ofReal_pos.2 (lt_of_le_of_ne hL fun h3 => hxy ?_), ENNReal.ofReal_ne_top⟩
  rw [← h0, ← h1, ← h3]

/-- CAT(0) spaces are geodesic. -/
theorem isGeodesicSpace_of_isCATZero {X : Type*} [PseudoEMetricSpace X]
    (h : EMetric.IsCATZero X) : IsGeodesicSpace X :=
  h.2.1

/-- Hyperbolic spaces in the sense of slim triangles are geodesic. -/
theorem isGeodesicSpace_of_isSlimHyperbolic {X : Type*} [PseudoEMetricSpace X] {δ : ℝ}
    (h : EMetric.IsSlimHyperbolic X δ) : IsGeodesicSpace X :=
  h.1

end Published.Geometry.GeodesicSpaceSanity
