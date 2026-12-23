/-
Tests for proper arcs.
-/
import Canon.Lemmas.Links2.ProperArc
import Canon.Published2.ProperArc
import Canon.Surface.SmoothRelMulticurve

/-!
# Tests for proper arcs

An arc of a parabola over a segment of the boundary line of the half-plane is a proper arc, and
there are proper arcs with a double point.  An arc that reaches the boundary tangentially is no
proper arc, nor is one with a cusp.  In a surface without boundary there are no proper arcs.

A proper arc without double points is a relative multicurve with one component.
-/

namespace Published2.ProperArcSanity

open scoped Manifold ContDiff
open Set Surface Surface.HalfPlaneArcs ProperArc

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- In a surface without boundary there are no proper arcs. -/
theorem not_isProperArc_of_boundaryless [BoundarylessManifold I S] (γ : ℝ → S) :
    ¬ IsProperArc I γ := fun h =>
  absurd ((h.mem_boundary_iff 0 (left_mem_Icc.2 zero_le_one)).2 (.inl rfl))
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _)

end General

section Embedded

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A proper arc without double points is a relative multicurve, with its two ends as end points. -/
theorem isSmoothRelMulticurve_of_injOn {γ : ℝ → F} (h : IsProperArc (𝓡∂ 2) γ)
    (hi : InjOn γ (Icc 0 1)) : IsSmoothRelMulticurve {γ 0, γ 1} (γ '' Icc 0 1) := by
  refine ⟨0, 1, fun i => i.elim0, fun _ => γ, fun i => i.elim0, fun _ => ⟨h.contMDiffOn,
    h.mfderivWithin_ne_zero, hi, h.mem_boundary_iff, h.notMem_boundaryTangentSpace⟩,
    fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0, ?_, ?_⟩
  · rw [iUnion_of_empty, empty_union, iUnion_const]
  · ext x
    simp [eq_comm]

end Embedded

section HalfPlane

/-- The arc of the parabola `x₀ = (1 - x₁) (1 + x₁)` over the segment from `-1` to `1` of the
boundary line is a proper arc of the half-plane. -/
theorem isProperArc_parabola :
    IsProperArc (𝓡∂ 2) (graphCurve (fun x => 1 * ((x - -1) * (1 - x))) (-1) 1) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := arch_spec (a := -1) (b := 1) (h := 1) (by norm_num) one_pos
  exact ⟨h1, h2, h4, h5⟩

/-- The arc `x₀ = ((1 - x₁) (1 + x₁)) ^ 2` over the same segment is no proper arc, since it is
tangent to the boundary at its ends. -/
theorem not_isProperArc_tangent :
    ¬ IsProperArc (𝓡∂ 2) (graphCurve (fun x => ((1 - x) * (1 + x)) ^ 2) (-1) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine h.notMem_boundaryTangentSpace 0 (.inl rfl)
    ((mfderivWithin_graphCurve_mem_boundaryTangentSpace_iff (by fun_prop) (by norm_num)
      (fun x _ => sq_nonneg _) h0 ((h.mem_boundary_iff 0 h0).2 (.inl rfl))).2 ?_)
  have hd := (((hasDerivAt_id' (-1 : ℝ)).const_sub 1).fun_mul
    ((hasDerivAt_id' (-1 : ℝ)).const_add 1)).fun_pow 2
  rw [mul_zero, add_zero, hd.deriv]
  norm_num

/-- A proper arc may cross itself: the curve `x₀ = 1 - s ^ 2`, `x₁ = s (s ^ 2 - 1 / 4)`, where `s`
runs from `-1` to `1`, is a proper arc of the half-plane with a double point. -/
theorem exists_isProperArc_not_injOn :
    ∃ γ : ℝ → EuclideanHalfSpace 2, IsProperArc (𝓡∂ 2) γ ∧ ¬ InjOn γ (Icc 0 1) := by
  have hf₀ : ContDiff ℝ ∞ fun t : ℝ => 1 - (2 * t - 1) ^ 2 := by fun_prop
  have hf₁ : ContDiff ℝ ∞ fun t : ℝ => (2 * t - 1) * ((2 * t - 1) ^ 2 - 1 / 4) := by fun_prop
  have hs (t : ℝ) := ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have hd₀ (t : ℝ) : deriv (fun t : ℝ => 1 - (2 * t - 1) ^ 2) t = 4 * (1 - 2 * t) := by
    rw [(((hs t).fun_pow 2).const_sub 1).deriv]
    ring
  have hd₁ (t : ℝ) : deriv (fun t : ℝ => (2 * t - 1) * ((2 * t - 1) ^ 2 - 1 / 4)) t =
      6 * (2 * t - 1) ^ 2 - 1 / 2 := by
    rw [((hs t).fun_mul (((hs t).fun_pow 2).sub_const (1 / 4))).deriv]
    ring
  refine ⟨fun t => ⟨!₂[max (1 - (2 * t - 1) ^ 2) 0, (2 * t - 1) * ((2 * t - 1) ^ 2 - 1 / 4)],
    by simp⟩, (isProperArc_halfPlane_iff hf₀ hf₁ (fun t ht => ?_) fun t _ => rfl).2
    ⟨fun t _ => ?_, fun t _ => ⟨fun h => ?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩
  · exact max_eq_left (by nlinarith [ht.1, ht.2])
  · rw [hd₀, hd₁]
    by_contra! h
    have : t = 1 / 2 := by linarith [h.1]
    rw [this] at h
    norm_num at h
  · have : t * (t - 1) = 0 := by linear_combination -1 / 4 * h
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num
  · rw [hd₀]
    norm_num
  · rw [hd₀]
    norm_num
  · have := @h (1 / 4) ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    norm_num at this

/-- The curve `x₀ = t (1 - t)`, `x₁ = (2 t - 1) ^ 3` of the half-plane leaves the boundary and
returns to it transversally, but it is no proper arc, as it has a cusp at `t = 1 / 2`. -/
theorem not_isProperArc_cusp :
    ¬ IsProperArc (𝓡∂ 2) (S := EuclideanHalfSpace 2)
      fun t => ⟨!₂[max (t * (1 - t)) 0, (2 * t - 1) ^ 3], by simp⟩ := by
  intro h
  rw [isProperArc_halfPlane_iff (f₀ := fun t => t * (1 - t)) (f₁ := fun t => (2 * t - 1) ^ 3)
    (by fun_prop) (by fun_prop) (fun t ht => max_eq_left (mul_nonneg ht.1 (sub_nonneg.2 ht.2)))
    fun t _ => rfl] at h
  have h1 := h.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [((hasDerivAt_id' (1 / 2 : ℝ)).fun_mul ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)).deriv,
    ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1).fun_pow 3).deriv] at h1
  norm_num at h1

end HalfPlane

end Published2.ProperArcSanity
