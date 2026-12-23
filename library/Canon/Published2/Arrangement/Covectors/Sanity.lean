/-
Tests for covectors and separation sets.
-/
import Canon.Published2.Arrangement.Covectors
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for covectors and separation sets

* two points of a line cut it into five cells; the coordinate hyperplanes of a space have all
  sign vectors as covectors;
* covectors are closed under composition;
* two points are on different sides of the hyperplanes that the open segment between them crosses
  from one side to the other; none does exactly when a closed cell contains both points.
-/

namespace Published2.Arrangement.Sanity

open Set Topology

/-! ### Covectors -/

/-- Two points cut a line into five cells. -/
theorem covectors_line :
    covectors ![AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1] univ =
      {![-1, -1], ![0, -1], ![1, -1], ![1, 0], ![1, 1]} := by
  have key : ∀ x : ℝ, signVector ![AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1] x =
      ![SignType.sign x, SignType.sign (x - 1)] := fun x => by
    funext i
    fin_cases i <;> simp [signVector]
  apply Subset.antisymm
  · rintro _ ⟨x, -, rfl⟩
    rw [key]
    rcases lt_trichotomy x 0 with h0 | rfl | h0
    · simp [sign_neg h0, sign_neg (show x - 1 < 0 by linarith)]
    · simp
    · rcases lt_trichotomy x 1 with h1 | rfl | h1
      · simp [sign_pos h0, sign_neg (sub_neg.2 h1)]
      · simp
      · simp [sign_pos h0, sign_pos (sub_pos.2 h1)]
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨-1, trivial, by rw [key]; norm_num⟩
    · exact ⟨0, trivial, by rw [key]; norm_num⟩
    · exact ⟨1 / 2, trivial, by rw [key]; norm_num⟩
    · exact ⟨1, trivial, by rw [key]; norm_num⟩
    · exact ⟨2, trivial, by rw [key]; norm_num⟩

/-- The coordinate hyperplanes of a space have all sign vectors as covectors. -/
theorem covectors_coordinates (ι : Type*) :
    covectors (fun i : ι => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap) univ = univ := by
  refine eq_univ_of_forall fun σ => ⟨fun i => (σ i : ℝ), trivial, funext fun i => ?_⟩
  simp only [signVector, LinearMap.coe_toAffineMap, LinearMap.proj_apply]
  cases σ i <;> simp

section

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] (f : ι → E →ᵃ[ℝ] ℝ)

/-- The value of an affine function on a segment. -/
theorem apply_lineMap (g : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    g (AffineMap.lineMap x y t) = (1 - t) * g x + t * g y := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

/-- **Composition of covectors**: finitely many hyperplanes have, near a point `x` in the
direction of a point `y`, a point on the sides of `x` and, for those through `x`, of `y`. -/
theorem exists_composition [Finite ι] (x y : E) : ∃ z, ∀ i,
    signVector f z i = if signVector f x i = 0 then signVector f y i else signVector f x i := by
  have hc : ∀ i, Continuous fun t : ℝ => f i (AffineMap.lineMap x y t) := fun i => by
    simp only [apply_lineMap]
    fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, signVector f (AffineMap.lineMap x y t) i =
      if signVector f x i = 0 then signVector f y i else signVector f x i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hi : Filter.Tendsto (fun t : ℝ => f i (AffineMap.lineMap x y t)) (𝓝[>] 0) (𝓝 (f i x)) := by
      simpa using ((hc i).tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [signVector, sign_eq_zero_iff]
    rcases lt_trichotomy (f i x) 0 with hx | hx | hx
    · filter_upwards [hi.eventually_lt_const hx] with t ht
      rw [if_neg hx.ne, sign_neg hx, sign_neg ht]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [if_pos hx, apply_lineMap, hx, mul_zero, zero_add, sign_mul, sign_pos ht, one_mul]
    · filter_upwards [hi.eventually_const_lt hx] with t ht
      rw [if_neg hx.ne', sign_pos hx, sign_pos ht]
  exact ⟨_, h.exists.choose_spec⟩

/-- The covectors of finitely many functions on the whole space are closed under composition. -/
theorem composition_mem_covectors [Finite ι] {σ τ : ι → SignType} (hσ : σ ∈ covectors f univ)
    (hτ : τ ∈ covectors f univ) :
    (fun i => if σ i = 0 then τ i else σ i) ∈ covectors f univ := by
  obtain ⟨x, -, rfl⟩ := hσ
  obtain ⟨y, -, rfl⟩ := hτ
  obtain ⟨z, hz⟩ := exists_composition f x y
  exact ⟨z, trivial, funext hz⟩

/-! ### Separation sets -/

/-- Opposite entries count; an entry that is zero or the same does not. -/
theorem separationSet_signs :
    separationSet ![(1 : SignType), 0, -1, 1, 0] ![-1, 1, 1, 1, 0] = {0, 2} := by
  ext i
  fin_cases i <;> simp [separationSet]

/-- Two points have opposite signs exactly when the product of the values is negative. -/
theorem mem_separationSet_iff_mul_neg {x y : E} {i : ι} :
    i ∈ separationSet (signVector f x) (signVector f y) ↔ f i x * f i y < 0 := by
  simp only [separationSet, signVector, mem_ofPred_eq]
  rcases lt_trichotomy (f i x) 0 with hx | hx | hx
  · rw [sign_neg hx, neg_neg, sign_eq_one_iff, mul_neg_iff]
    simp [hx, hx.not_gt]
  · simp [hx]
  · rw [sign_pos hx, sign_eq_neg_one_iff, mul_neg_iff]
    simp [hx, hx.not_gt]

/-- Two points are on **different sides** of a hyperplane exactly when the function of the
hyperplane vanishes at one point only of the segment between them and at neither end. -/
theorem mem_separationSet_iff {x y : E} {i : ι} :
    i ∈ separationSet (signVector f x) (signVector f y) ↔
      f i x ≠ 0 ∧ f i y ≠ 0 ∧ ∃ z ∈ segment ℝ x y, f i z = 0 := by
  rw [mem_separationSet_iff_mul_neg, segment_eq_image_lineMap]
  simp only [exists_mem_image, apply_lineMap]
  constructor
  · intro h
    have hx : f i x ≠ 0 := left_ne_zero_of_mul h.ne
    have hy : f i y ≠ 0 := right_ne_zero_of_mul h.ne
    have hxy : f i x - f i y ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at h
      exact (mul_self_nonneg _).not_gt h
    refine ⟨hx, hy, f i x / (f i x - f i y), ?_, by field_simp; ring⟩
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_nonneg h1.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_nonneg_of_nonpos h1.le (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
  · rintro ⟨hx, hy, t, ⟨h0, h1⟩, ht⟩
    by_contra h
    rw [not_lt] at h
    have hp : 0 < f i x * f i y := h.lt_of_ne' (mul_ne_zero hx hy)
    have e : (1 - t) * f i x * f i x + t * (f i x * f i y) = 0 := by linear_combination f i x * ht
    have hxx := mul_self_pos.2 hx
    rcases h0.eq_or_lt with rfl | h0
    · simp [hx] at ht
    · nlinarith [mul_pos h0 hp, mul_nonneg (sub_nonneg.2 h1) hxx.le]

/-- No hyperplane separates two points exactly when one closed cell contains both. -/
theorem separationSet_eq_empty_iff {x y : E} :
    separationSet (signVector f x) (signVector f y) = ∅ ↔
      ∃ z, IsFace (signVector f x) (signVector f z) ∧
        IsFace (signVector f y) (signVector f z) := by
  constructor
  · intro h
    have h' : ∀ i, 0 ≤ f i x * f i y := fun i =>
      not_lt.1 fun hi => (h ▸ (mem_separationSet_iff_mul_neg f).2 hi : i ∈ (∅ : Set ι))
    have hz : ∀ i, f i (AffineMap.lineMap x y (1 / 2 : ℝ)) = (f i x + f i y) / 2 := fun i => by
      rw [apply_lineMap]
      ring
    refine ⟨AffineMap.lineMap x y (1 / 2 : ℝ), fun i hi => ?_, fun i hi => ?_⟩ <;>
      simp only [signVector, hz, ne_eq, sign_eq_zero_iff] at hi ⊢
    · rcases lt_or_gt_of_ne hi with hx | hx
      · have hy : f i y ≤ 0 := by nlinarith [h' i]
        rw [sign_neg hx, sign_neg (by linarith)]
      · have hy : 0 ≤ f i y := by nlinarith [h' i]
        rw [sign_pos hx, sign_pos (by linarith)]
    · rcases lt_or_gt_of_ne hi with hy | hy
      · have hx : f i x ≤ 0 := by nlinarith [h' i]
        rw [sign_neg hy, sign_neg (by linarith)]
      · have hx : 0 ≤ f i x := by nlinarith [h' i]
        rw [sign_pos hy, sign_pos (by linarith)]
  · rintro ⟨z, hx, hy⟩
    refine eq_empty_of_forall_notMem fun i ⟨h0, hi⟩ => ?_
    have e := (hx i h0).trans (hy i fun h => h0 (SignType.neg_eq_zero_iff.1 (hi.symm.trans h))).symm
    rw [hi] at e
    exact h0 (SignType.self_eq_neg_iff.1 e)

end

end Published2.Arrangement.Sanity
