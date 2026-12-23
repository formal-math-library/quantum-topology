/-
Tests for the exponential map of a metric space.
-/
import Canon.Published.Geometry.LocalGeodesicSpace
import Canon.Published2.Metric.Geodesic.Sanity

/-!
# Tests for `Published.Geometry.exponentialMap`

In a strictly convex normed space, such as a Euclidean space, the exponential map is an isometry
onto the space. On the circle of length one infinitely many local geodesics from `0` end in `0`:
among them are the curves that wind around the circle `k` times. In every metric space a geodesic
from `p` to `x` gives a point of the space of local geodesics that the exponential map sends to
`x`, and the exponential map does not increase distances.
-/

namespace Published.Geometry

open Set Published2.Metric

/-- In a strictly convex space the exponential map is an isometry onto the space. -/
theorem exists_isometryEquiv_exponentialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (p : E) : ∃ e : localGeodesicsFrom p ≃ᵢ E, ⇑e = exponentialMap p :=
  (GeodesicSanity.exists_isometryEquiv p).imp fun _ => funext

/-- The exponential map of the line at `2` sends the curve `t ↦ 2 + 3 t` to `5`. -/
theorem exponentialMap_real :
    ∀ h : (⟨fun t : unitInterval => 2 + 3 * (t : ℝ), by fun_prop⟩ : C(unitInterval, ℝ)) ∈
      localGeodesicsFrom 2, exponentialMap (2 : ℝ) ⟨_, h⟩ = 5 := by
  intro h
  norm_num [exponentialMap]

/-- The curve that winds `k` times around the circle of length one is a local geodesic. -/
theorem winding_mem (k : ℕ) :
    (⟨fun t : unitInterval => ((k * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)), by fun_prop⟩ :
      C(unitInterval, AddCircle (1 : ℝ))) ∈ localGeodesicsFrom 0 :=
  ⟨by simp, _, GeodesicSanity.isLocalGeodesicWith_circle one_pos k.cast_nonneg _⟩

/-- On the circle infinitely many local geodesics from `0` end in `0`: the exponential map of a
space that is not simply connected is not injective. -/
theorem infinite_preimage_circle :
    (exponentialMap (0 : AddCircle (1 : ℝ)) ⁻¹' {0}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ⟨_, winding_mem k⟩)
    (fun k l hkl => ?_) fun k => ?_
  · have ht : (2 * (|(k : ℝ) - l| + 1))⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [abs_nonneg ((k : ℝ) - l)])⟩
    have h := DFunLike.congr_fun (congrArg Subtype.val hkl) (⟨_, ht⟩ : unitInterval)
    simp only [ContinuousMap.coe_mk] at h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul, ← norm_eq_zero,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2, abs_eq_zero, mul_eq_zero, sub_eq_zero,
      Nat.cast_inj] at h
    · exact h.resolve_right (by positivity)
    · rw [abs_mul, abs_one, abs_of_nonneg ht.1, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
        two_pos]
      linarith
  · change ((k * ((1 : unitInterval) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [Set.Icc.coe_one, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The exponential map does not increase distances. -/
theorem lipschitzWith_exponentialMap (p : X) : LipschitzWith 1 (exponentialMap p) :=
  LipschitzWith.of_dist_le_mul fun c c' => by
    rw [NNReal.coe_one, one_mul]
    exact ContinuousMap.dist_apply_le_dist 1

/-- A geodesic path from `p` to `x` is a local geodesic from `p` that the exponential map sends to
`x`. -/
theorem exists_exponentialMap_eq {p x : X} {γ : Path p x} (h : IsGeodesicPath γ) :
    ∃ c : localGeodesicsFrom p, c.1 = γ.toContinuousMap ∧ exponentialMap p c = x :=
  ⟨⟨γ.toContinuousMap, γ.source, _, GeodesicSanity.isLocalGeodesicWith_of_isGeodesicPath h⟩, rfl,
    γ.target⟩

end Metric

end Published.Geometry
