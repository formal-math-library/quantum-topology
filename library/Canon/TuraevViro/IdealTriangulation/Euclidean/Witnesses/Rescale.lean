/-
Barycentric coordinates of a truncated tetrahedron that do not depend on the cutting planes.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rescaled coordinates

Let `x a` be the barycentric coordinates of a point of a truncated tetrahedron and `g a` its
distances from the four cutting planes.  The numbers `2 * x a / (s * g a + 3 * x a)` do not exceed
`2 / 3`, with equality on the plane `a`.  For exactly one `s > 0` their sum is `1`, and then they
are the coordinates of a point in a tetrahedron cut at `2 / 3`.
-/

namespace ComparisonTheorems.IdealTriangulation.EuclideanSanity

open Filter Topology

/-- The coordinates `x`, rescaled by the distances `g` from the cutting planes. -/
noncomputable def rescale (x g : Fin 4 → ℝ) (s : ℝ) (a : Fin 4) : ℝ :=
  2 * x a / (s * g a + 3 * x a)

/-- The properties of the coordinates `x` and the distances `g` of a point of a truncated
tetrahedron: it lies on at most one cutting plane, and not on an opposite face there, and it is no
vertex. -/
structure IsPlace (x g : Fin 4 → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ x a
  nonneg' : ∀ a, 0 ≤ g a
  pos_of_eq_zero : ∀ a, g a = 0 → 0 < x a
  pos_of_ne : ∀ a b, a ≠ b → g a = 0 → 0 < g b
  exists_pos : ∃ a b, a ≠ b ∧ 0 < x a ∧ 0 < x b

variable {x g : Fin 4 → ℝ}

namespace IsPlace

/-- Some coordinate is positive where the point does not lie on the cutting plane. -/
theorem exists_pos_pos (h : IsPlace x g) : ∃ a, 0 < x a ∧ 0 < g a := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.exists_pos
  rcases (h.nonneg' a).eq_or_lt with h1 | h1
  · exact ⟨b, hb, h.pos_of_ne a b hab h1.symm⟩
  · exact ⟨a, ha, h1⟩

/-- The denominators of the rescaled coordinates are positive. -/
theorem denom_pos (h : IsPlace x g) {s : ℝ} (hs : 0 < s) (a : Fin 4) : 0 < s * g a + 3 * x a := by
  rcases (h.nonneg' a).eq_or_lt with h1 | h1
  · rw [← h1, mul_zero, zero_add]
    exact mul_pos three_pos (h.pos_of_eq_zero a h1.symm)
  · exact add_pos_of_pos_of_nonneg (mul_pos hs h1) (mul_nonneg zero_le_three (h.nonneg a))

/-- The rescaled coordinates are not negative. -/
theorem rescale_nonneg (h : IsPlace x g) {s : ℝ} (hs : 0 < s) (a : Fin 4) : 0 ≤ rescale x g s a :=
  div_nonneg (mul_nonneg zero_le_two (h.nonneg a)) (h.denom_pos hs a).le

/-- A rescaled coordinate vanishes exactly when the coordinate does. -/
theorem rescale_eq_zero_iff (h : IsPlace x g) {s : ℝ} (hs : 0 < s) {a : Fin 4} :
    rescale x g s a = 0 ↔ x a = 0 := by
  rw [rescale, div_eq_zero_iff, or_iff_left (h.denom_pos hs a).ne']
  simp

/-- No rescaled coordinate exceeds `2 / 3`. -/
theorem rescale_le (h : IsPlace x g) {s : ℝ} (hs : 0 < s) (a : Fin 4) :
    rescale x g s a ≤ 2 / 3 := by
  rw [rescale, div_le_div_iff₀ (h.denom_pos hs a) three_pos]
  have := mul_nonneg hs.le (h.nonneg' a)
  linarith

/-- A rescaled coordinate is `2 / 3` exactly on the cutting plane. -/
theorem rescale_eq_iff (h : IsPlace x g) {s : ℝ} (hs : 0 < s) {a : Fin 4} :
    rescale x g s a = 2 / 3 ↔ g a = 0 := by
  rw [rescale, div_eq_div_iff (h.denom_pos hs a).ne' three_ne_zero]
  constructor
  · intro h1
    exact (mul_eq_zero.1 (by linarith : s * g a = 0)).resolve_left hs.ne'
  · intro h1
    rw [h1]
    ring

/-- The sum of the rescaled coordinates decreases with the parameter. -/
theorem sum_rescale_lt (h : IsPlace x g) {s s' : ℝ} (hs : 0 < s) (hss : s < s') :
    ∑ a, rescale x g s' a < ∑ a, rescale x g s a := by
  obtain ⟨a, ha, ha'⟩ := h.exists_pos_pos
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
  · have := h.nonneg b
    have := h.nonneg' b
    exact div_le_div_of_nonneg_left (by positivity) (h.denom_pos hs b) (by gcongr)
  · exact div_lt_div_of_pos_left (by positivity) (h.denom_pos hs a) (by gcongr)

/-- At most one parameter makes the sum `1`. -/
theorem eq_of_sum_eq (h : IsPlace x g) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h1 : ∑ a, rescale x g s a = 1) (h2 : ∑ a, rescale x g s' a = 1) : s = s' := by
  rcases lt_trichotomy s s' with h3 | h3 | h3
  · exact absurd (h.sum_rescale_lt hs h3) (by rw [h1, h2]; exact lt_irrefl _)
  · exact h3
  · exact absurd (h.sum_rescale_lt hs' h3) (by rw [h1, h2]; exact lt_irrefl _)

/-- Some parameter makes the sum `1`. -/
theorem exists_sum_eq (h : IsPlace x g) : ∃ s, 0 < s ∧ ∑ a, rescale x g s a = 1 := by
  have h0 : 1 < ∑ a, rescale x g 0 a := by
    obtain ⟨a, b, hab, ha, hb⟩ := h.exists_pos
    have key : ∀ c, 0 < x c → rescale x g 0 c = 2 / 3 := fun c hc => by
      rw [rescale, zero_mul, zero_add, mul_div_mul_right _ _ hc.ne']
    have h1 : ∑ c ∈ {a, b}, rescale x g 0 c ≤ ∑ c, rescale x g 0 c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => by
        have := h.nonneg c
        rw [rescale, zero_mul, zero_add]
        positivity
    rw [Finset.sum_pair hab, key a ha, key b hb] at h1
    linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ a ≠ a₀, 0 < g a := by
    by_cases hg : ∃ a, g a = 0
    · obtain ⟨a₀, h1⟩ := hg
      exact ⟨a₀, fun a ha => h.pos_of_ne a₀ a ha.symm h1⟩
    · exact ⟨0, fun a _ => (h.nonneg' a).lt_of_ne fun h1 => hg ⟨a, h1.symm⟩⟩
  have hlim : Tendsto (fun s => ∑ a ∈ Finset.univ.erase a₀, rescale x g s a) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (ι := Fin 4) (s := Finset.univ.erase a₀)]
    refine tendsto_finsetSum _ fun a ha => ?_
    exact ((tendsto_id.atTop_mul_const (ha₀ a (Finset.ne_of_mem_erase ha))).atTop_add
      tendsto_const_nhds).const_div_atTop _
  obtain ⟨S, hS, hS0⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
    (eventually_gt_atTop 0)).exists
  have hS1 : ∑ a, rescale x g S a < 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    linarith [h.rescale_le hS0 a₀]
  have hcont : ContinuousOn (fun s => ∑ a, rescale x g s a) (Set.Icc 0 S) := by
    refine continuousOn_finsetSum _ fun a _ => ?_
    rcases (h.nonneg a).eq_or_lt with h1 | h1
    · simp only [rescale, ← h1, mul_zero, zero_div]
      exact continuousOn_const
    · refine continuousOn_const.div (by fun_prop) fun s hs => ?_
      have := mul_nonneg hs.1 (h.nonneg' a)
      positivity
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' hS0.le hcont ⟨hS1.le, h0.le⟩
  refine ⟨s, hs.1.lt_of_ne ?_, hs1⟩
  rintro rfl
  exact h0.ne' hs1

end IsPlace

/-- The parameter can be chosen continuously. -/
theorem exists_continuous_scale {P : Type*} [TopologicalSpace P] {x g : P → Fin 4 → ℝ}
    (hx : Continuous x) (hg : Continuous g) (h : ∀ p, IsPlace (x p) (g p)) :
    ∃ s : P → ℝ, Continuous s ∧ (∀ p, 0 < s p) ∧ ∀ p, ∑ a, rescale (x p) (g p) (s p) a = 1 := by
  choose s hs hs1 using fun p => (h p).exists_sum_eq
  have hc : ∀ {μ : ℝ}, 0 < μ → Continuous fun p => ∑ a, rescale (x p) (g p) μ a := fun hμ => by
    refine continuous_finsetSum _ fun a _ => ?_
    exact ((continuous_const.mul ((continuous_apply a).comp hx))).div
      ((continuous_const.mul ((continuous_apply a).comp hg)).add
        (continuous_const.mul ((continuous_apply a).comp hx))) fun p => ((h p).denom_pos hμ a).ne'
  refine ⟨s, continuous_iff_continuousAt.2 fun p =>
    tendsto_order.2 ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩, hs, hs1⟩
  · rcases le_or_gt μ 0 with h0 | h0
    · exact .of_forall fun q => h0.trans_lt (hs q)
    · have h1 : 1 < ∑ a, rescale (x p) (g p) μ a := hs1 p ▸ (h p).sum_rescale_lt h0 hμ
      filter_upwards [(hc h0).continuousAt.eventually (lt_mem_nhds h1)] with q hq
      by_contra h2
      rcases (not_lt.1 h2).eq_or_lt with h3 | h3
      · rw [← h3, hs1] at hq
        exact lt_irrefl _ hq
      · have := (h q).sum_rescale_lt (hs q) h3
        rw [hs1] at this
        exact lt_asymm this hq
  · have h0 : 0 < μ := (hs p).trans hμ
    have h1 : ∑ a, rescale (x p) (g p) μ a < 1 := hs1 p ▸ (h p).sum_rescale_lt (hs p) hμ
    filter_upwards [(hc h0).continuousAt.eventually (gt_mem_nhds h1)] with q hq
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with h3 | h3
    · rw [h3, hs1] at hq
      exact lt_irrefl _ hq
    · have := (h q).sum_rescale_lt h0 h3
      rw [hs1] at this
      exact lt_asymm this hq

end ComparisonTheorems.IdealTriangulation.EuclideanSanity
