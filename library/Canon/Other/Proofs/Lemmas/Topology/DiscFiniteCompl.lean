import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# The closed disc minus finitely many points is path connected
-/

open Complex Set

namespace Canon

/-- Through a point `x`, the point `s` lies on at most one of the segments from `x` to the points
of the perpendicular bisector of `x` and `y`. -/
theorem exists_finite_bisector_bad {x y : ℂ} (hxy : x ≠ y) {S : Set ℂ} (hS : S.Finite)
    (hx : x ∉ S) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ t ∉ T,
      ∀ a : ℝ, x + (a : ℂ) * ((y - x) * ((1 / 2 : ℝ) + t * I)) ∉ S := by
  refine ⟨(fun s => ((s - x) / (y - x)).im / (2 * ((s - x) / (y - x)).re)) '' S, hS.image _,
    fun t ht a hs => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact hx (by simpa using hs)
  · refine ht ⟨_, hs, ?_⟩
    have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    simp only [add_sub_cancel_left]
    rw [show (a : ℂ) * ((y - x) * ((1 / 2 : ℝ) + t * I)) / (y - x) =
      (a : ℂ) * ((1 / 2 : ℝ) + t * I) by field_simp]
    simp [mul_re, mul_im]
    field_simp

/-- The closed unit disc minus a finite set is path connected. -/
theorem joinedIn_closedBall_diff_finite {S : Set ℂ} (hS : S.Finite) {x y : ℂ}
    (hx : x ∈ Metric.closedBall 0 1 \ S) (hy : y ∈ Metric.closedBall 0 1 \ S) :
    JoinedIn (Metric.closedBall 0 1 \ S) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact JoinedIn.refl hx
  obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_bisector_bad hxy hS hx.2
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_bisector_bad hxy.symm hS hy.2
  have hm : ‖(x + y) / 2‖ < 1 := by
    have h1 : normSq x ≤ 1 := by
      rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hx.1)
    have h2 : normSq y ≤ 1 := by
      rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy.1)
    have h3 : 0 < normSq (x - y) := normSq_pos.2 (sub_ne_zero.2 hxy)
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, map_div₀, normSq_ofNat]
    rw [normSq_sub] at h3
    rw [normSq_add, div_lt_one (by norm_num)]
    linarith
  let δ : ℝ := (1 - ‖(x + y) / 2‖) / ‖y - x‖
  have hδ : 0 < δ := div_pos (sub_pos.2 hm) (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm))
  obtain ⟨t, ⟨ht0, htδ⟩, ht⟩ :=
    ((Set.Ioo_infinite hδ).sdiff (hT₁.union (hT₂.image Neg.neg))).nonempty
  simp only [mem_union, not_or] at ht
  let z : ℂ := x + (y - x) * ((1 / 2 : ℝ) + t * I)
  have hz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, show z = (x + y) / 2 + (y - x) * (t * I) by
      simp only [z]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht0.le]
    have := (lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm))).1 htδ
    linarith
  have seg : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, (∀ a : ℝ, w + (a : ℂ) * (z - w) ∉ S) →
      JoinedIn (Metric.closedBall 0 1 \ S) w z := fun w hw h => by
    refine JoinedIn.of_segment_subset fun p hp => ⟨(convex_closedBall _ _).segment_subset hw hz hp,
      ?_⟩
    obtain ⟨a, -, rfl⟩ := (segment_eq_image' ℝ w z).subset hp
    simpa [Complex.real_smul] using h a
  have j₁ : JoinedIn (Metric.closedBall 0 1 \ S) x z := seg x hx.1 fun a => by
    simpa [z] using h₁ t ht.1 a
  have j₂ : JoinedIn (Metric.closedBall 0 1 \ S) y z := seg y hy.1 fun a => by
    have := h₂ (-t) (fun h => ht.2 ⟨-t, h, neg_neg t⟩) a
    rw [show z - y = (x - y) * ((1 / 2 : ℝ) + (-t : ℝ) * I) by simp only [z]; push_cast; ring]
    exact this
  exact j₁.trans j₂.symm

end Canon
