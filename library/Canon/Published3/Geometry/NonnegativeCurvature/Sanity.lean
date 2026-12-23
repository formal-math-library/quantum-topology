/-
Tests for metric spaces of non-negative curvature.
-/
import Canon.Lemmas.Geometry.CATZero.Contractible
import Canon.Published.Geometry.GeodesicSpace.Sanity
import Canon.Published2.Metric.Geodesic.Sanity
import Canon.Published3.Geometry.GeodesicallyConvex
import Canon.Published3.Geometry.NonnegativeCurvature
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Tests for spaces of non-negative curvature

* The comparison with triangles is an inequality between squares of distances.
* Inner product spaces have non-negative curvature, and so have their quotients by isometries, such
  as the circle, and their convex subsets.
* The plane with the maximum norm does not have non-negative curvature, nor has a pair of points.
-/

namespace Published3

open Set Published.Geometry Published.Geometry.GeodesicSpaceSanity Published2.Metric

/-- The distance of a point to the points of a segment, by the theorem of Stewart. -/
theorem dist_lineMap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p x y : E)
    (t : ℝ) : dist p (AffineMap.lineMap x y t) ^ 2 =
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have h₁ : p - AffineMap.lineMap x y t = (1 - t) • (p - x) + t • (p - y) := by
    rw [AffineMap.lineMap_apply_module]
    module
  have h₂ : x - y = (p - y) - (p - x) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, h₁, h₂]
  generalize p - x = a
  generalize p - y = b
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

section Metric

variable {X : Type*} [MetricSpace X]

/-- A geodesic space has non-negative curvature if and only if the distances from a point to the
points of a geodesic satisfy an inequality, in which the plane has equality. -/
theorem isNonnegativelyCurved_iff : IsNonnegativelyCurved X ↔
    IsGeodesicSpace X ∧ ∀ (p x y : X) (γ : Path x y), IsGeodesicPath γ → ∀ t : unitInterval,
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 ≤
        dist p (γ t) ^ 2 := by
  refine and_congr_right fun _ => ⟨fun h p x y γ hγ t => ?_, fun h p x y γ hγ => ?_⟩
  · obtain ⟨x', y', hx, hxy, hy⟩ := EMetric.exists_euclidean_triangle
      (dist_nonneg (x := p) (y := y)) (dist_nonneg (x := p) (y := x))
      (dist_nonneg (x := x) (y := y))
      (by linarith [dist_triangle x p y, dist_comm x p])
      (by linarith [dist_triangle p x y]) (by linarith [dist_triangle p y x, dist_comm x y])
    rw [dist_comm] at hy
    rw [← hx, ← hy, ← hxy, ← dist_lineMap_sq]
    exact pow_le_pow_left₀ dist_nonneg (h p x y γ hγ 0 x' y' hx hy hxy t) 2
  · intro p' x' y' hx hy hxy t
    refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [dist_lineMap_sq, hx, hy, hxy]
    exact h p x y γ hγ t

/-- A geodesically convex subset of a space of non-negative curvature has non-negative curvature. -/
theorem IsNonnegativelyCurved.of_isGeodesicallyConvex (h : IsNonnegativelyCurved X) {C : Set X}
    (hC : IsGeodesicallyConvex C) : IsNonnegativelyCurved C := by
  refine ⟨isGeodesicSpace_iff_exists_isGeodesicPath.2 fun x y => ?_,
    fun p x y γ hγ => h.2 p x y (γ.map continuous_subtype_val) hγ⟩
  obtain ⟨γ, hγ⟩ := isGeodesicSpace_iff_exists_isGeodesicPath.1 h.1 x y
  exact ⟨⟨⟨fun t => ⟨γ t, hC x x.2 y y.2 γ hγ t⟩, by fun_prop⟩, Subtype.ext γ.source,
    Subtype.ext γ.target⟩, hγ⟩

end Metric

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quotient of an inner product space by a group of isometries has non-negative curvature.
More generally this is so for the image under a map that does not increase distances and for which
points have nearest preimages. -/
theorem isNonnegativelyCurved_of_surjective {X : Type*} [MetricSpace X] {f : E → X}
    (hf : Function.Surjective f) (hle : ∀ u v, dist (f u) (f v) ≤ dist u v)
    (hex : ∀ (u : E) (x : X), ∃ v, f v = x ∧ dist u v = dist (f u) x) :
    IsNonnegativelyCurved X := by
  refine isNonnegativelyCurved_iff.2
    ⟨isGeodesicSpace_iff_exists_isGeodesicPath.2 fun x y => ?_, fun p x y γ hγ t => ?_⟩
  · obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl, hv⟩ := hex u y
    have hc : Continuous f :=
      (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hle)).continuous
    refine ⟨(Path.segment u v).map hc, GeodesicSanity.isGeodesicPath_of_dist_le fun s t => ?_⟩
    rw [← hv, ← GeodesicSanity.isGeodesicPath_segment]
    exact hle _ _
  · obtain ⟨w, hw⟩ := hf (γ t)
    obtain ⟨p', rfl, hp⟩ := hex w p
    obtain ⟨u, rfl, hu⟩ := hex w x
    obtain ⟨v, rfl, hv⟩ := hex w y
    have h₁ := hγ t 0
    have h₂ := hγ t 1
    rw [γ.source, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1, ← hw,
      ← hu] at h₁
    rw [γ.target, dist_comm t, Subtype.dist_eq, Real.dist_eq, Icc.coe_one,
      abs_of_nonneg (sub_nonneg.2 t.2.2), ← hw, ← hv] at h₂
    have h₃ : dist u v = dist (f u) (f v) :=
      le_antisymm (by linarith [dist_triangle u w v, dist_comm u w]) (hle u v)
    rw [← h₃] at h₁ h₂
    rw [← hw, dist_comm _ (f w), ← hp, ← h₃, dist_comm w,
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ((dist_comm u w).trans h₁) h₂, dist_lineMap_sq]
    exact sub_le_sub_right (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hle _ _) 2) (sub_nonneg.2 t.2.2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hle _ _) 2) t.2.1)) _

/-- Example. Inner product spaces have non-negative curvature. -/
theorem isNonnegativelyCurved_innerProductSpace : IsNonnegativelyCurved E :=
  isNonnegativelyCurved_of_surjective (f := id) Function.surjective_id (fun _ _ => le_rfl)
    fun _ x => ⟨x, rfl, rfl⟩

end InnerProductSpace

/-- Example. A circle of any length has non-negative curvature. -/
theorem isNonnegativelyCurved_addCircle (L : ℝ) : IsNonnegativelyCurved (AddCircle L) := by
  have hd (u v : ℝ) : dist (u : AddCircle L) v = ‖((u - v : ℝ) : AddCircle L)‖ := dist_eq_norm _ _
  refine isNonnegativelyCurved_of_surjective (f := ((↑) : ℝ → AddCircle L))
    QuotientAddGroup.mk_surjective (fun u v => ?_) fun u x => ?_
  · rw [hd, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨v + round (L⁻¹ * (u - v)) * L, ?_, ?_⟩
    · rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        add_zero]
    · refine Eq.trans ?_ (hd u v).symm
      rw [AddCircle.norm_eq, Real.dist_eq, sub_add_eq_sub_sub]

/-- Non-example. The plane with the maximum norm does not have non-negative curvature. -/
theorem not_isNonnegativelyCurved_prod : ¬ IsNonnegativelyCurved (ℝ × ℝ) := by
  intro h
  have := (isNonnegativelyCurved_iff.1 h).2 (0, 0) (1, 0) (0, 1) _
    (GeodesicSanity.isGeodesicPath_segment _ _) ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [Prod.dist_eq, AffineMap.lineMap_apply_module] at this

/-- Non-example. A space of two points is not geodesic. -/
theorem not_isNonnegativelyCurved_pair : ¬ IsNonnegativelyCurved ({0, 1} : Set ℝ) := by
  intro h
  obtain ⟨γ, hγ⟩ := isGeodesicSpace_iff_exists_isGeodesicPath.1 h.1 ⟨0, by simp⟩ ⟨1, by simp⟩
  have := hγ 0 ⟨1 / 2, by norm_num, by norm_num⟩
  rw [γ.source, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq] at this
  rcases (γ ⟨1 / 2, by norm_num, by norm_num⟩).2 with h | h
  · norm_num [h] at this
  · norm_num [mem_singleton_iff.1 h] at this

end Published3
