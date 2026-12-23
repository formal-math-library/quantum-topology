/-
Tests for geodesically convex sets.
-/
import Canon.Published2.Metric.Geodesic.Sanity
import Canon.Published3.Geometry.GeodesicallyConvex
import Canon.Topology.MetricSpace.Geodesic

/-!
# Tests for geodesically convex sets

* Intersections of geodesically convex sets are geodesically convex.
* In a strictly convex normed space the geodesically convex sets are the convex sets.
* In the plane with the maximum norm there are more geodesics, and a straight line is not
  geodesically convex.
* In a metric space one may also take the geodesics that are parametrised by arc length.
-/

namespace Published3.GeodesicallyConvexSanity

open Set Published2.Metric

/-- The intersection of convex sets is convex. -/
theorem isGeodesicallyConvex_iInter {X : Type*} [PseudoMetricSpace X] {ι : Sort*} {C : ι → Set X}
    (h : ∀ i, IsGeodesicallyConvex (C i)) : IsGeodesicallyConvex (⋂ i, C i) :=
  fun x hx y hy γ hγ t => mem_iInter.2 fun i =>
    h i x (mem_iInter.1 hx i) y (mem_iInter.1 hy i) γ hγ t

/-- In a strictly convex space the geodesically convex sets are the convex sets. -/
theorem isGeodesicallyConvex_iff_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {C : Set E} : IsGeodesicallyConvex C ↔ Convex ℝ C := by
  refine ⟨fun h => convex_iff_segment_subset.2 fun x hx y hy => ?_, fun h x hx y hy γ hγ t => ?_⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    let γ : Path x y := ⟨⟨fun t => AffineMap.lineMap x y (t : ℝ), by fun_prop⟩, by simp, by simp⟩
    exact h x hx y hy γ ((GeodesicSanity.isGeodesicPath_iff_lineMap γ).2 fun _ => rfl) ⟨t, ht⟩
  · rw [(GeodesicSanity.isGeodesicPath_iff_lineMap γ).1 hγ]
    exact h.lineMap_mem hx hy t.2

/-- In the plane with the maximum norm the broken line from `(0, 0)` by `(1, 1)` to `(2, 0)` is a
geodesic. -/
theorem exists_isGeodesicPath_broken : ∃ γ : Path ((0, 0) : ℝ × ℝ) (2, 0),
    (∀ t, γ t = (2 * (t : ℝ), 1 - |1 - 2 * (t : ℝ)|)) ∧ IsGeodesicPath γ := by
  refine exists_isGeodesicPath_iff (c := fun t => (2 * t, 1 - |1 - 2 * t|)).2
    ⟨by simp, by norm_num, fun s _ t _ => ?_⟩
  have h₁ : dist (2 * s) (2 * t) = |s - t| * 2 := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_two, mul_comm]
  have h₂ : dist (1 - |1 - 2 * s|) (1 - |1 - 2 * t|) ≤ |s - t| * 2 := by
    rw [Real.dist_eq, sub_sub_sub_cancel_left]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [← abs_two, ← abs_mul, abs_two]
    congr 1
    ring
  rw [Prod.dist_eq, h₁, max_eq_left h₂]
  simp [Prod.dist_eq]

/-- So for the maximum norm the horizontal axis, a convex set, is not geodesically convex. -/
theorem not_isGeodesicallyConvex_axis : ¬ IsGeodesicallyConvex {v : ℝ × ℝ | v.2 = 0} := by
  intro h
  obtain ⟨γ, hγ, hg⟩ := exists_isGeodesicPath_broken
  have h1 := h (0, 0) rfl (2, 0) rfl γ hg ⟨1 / 2, by norm_num, by norm_num⟩
  rw [mem_ofPred_eq, hγ] at h1
  norm_num at h1

/-- In a metric space this is convexity for the geodesics that are parametrised by arc length. -/
theorem isGeodesicallyConvex_iff {X : Type*} [MetricSpace X] {C : Set X} :
    IsGeodesicallyConvex C ↔ Metric.IsGeodesicallyConvex C := by
  refine forall₄_congr fun x hx y hy => ?_
  obtain h0 | h0 := (dist_nonneg (x := x) (y := y)).eq_or_lt
  · refine iff_of_true (fun γ hγ t => ?_) fun c hc => ?_
    · have h1 := hγ t 0
      rw [← h0, mul_zero, γ.source, dist_eq_zero] at h1
      rwa [h1]
    · rw [← h0, Icc_self, image_singleton, hc.1]
      exact singleton_subset_iff.2 hx
  refine ⟨fun h c hc => ?_, fun h γ hγ t => ?_⟩
  · have hm : ∀ s ∈ Icc (0 : ℝ) 1, s * dist x y ∈ Icc 0 (dist x y) := fun s hs =>
      ⟨mul_nonneg hs.1 h0.le, mul_le_of_le_one_left h0.le hs.2⟩
    obtain ⟨γ, hγ, hg⟩ := exists_isGeodesicPath_iff (c := fun t => c (t * dist x y)).2
      ⟨by simpa using hc.1, by simpa using hc.2.1, fun s hs t ht => by
        rw [hc.2.2 _ (hm s hs) _ (hm t ht), ← sub_mul, abs_mul, abs_of_pos h0]⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 := h γ hg ⟨s / dist x y, div_nonneg hs.1 h0.le, (div_le_one h0).2 hs.2⟩
    rwa [hγ, div_mul_cancel₀ _ h0.ne'] at h1
  · obtain ⟨-, h1, h2, h3⟩ := (GeodesicSanity.isGeodesicPath_iff_isGeodesic h0 γ).1 hγ
    refine h (fun t => γ.extend (t / dist x y)) ⟨h1, h2, fun s hs t ht => ?_⟩ ⟨t * dist x y,
      ⟨mul_nonneg t.2.1 h0.le, mul_le_of_le_one_left h0.le t.2.2⟩, ?_⟩
    · rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _), ← edist_dist]
      exact h3 s hs t ht
    · beta_reduce
      rw [mul_div_cancel_right₀ _ h0.ne', γ.extend_extends']

end Published3.GeodesicallyConvexSanity
