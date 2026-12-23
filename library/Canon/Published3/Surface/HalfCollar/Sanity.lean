/-
Tests for half collars of closed curves.
-/
import Canon.Published3.Surface.HalfCollar
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for half collars of closed curves

* `isHalfCollar_compl_range_iff`: collars of a boundary circle of a surface.
* `isHalfCollar_bicollar`: one half of a two-sided collar.
* `isHalfCollar_inside`, `isHalfCollar_outside`: the two sides of the unit circle in the plane.
* `isEmbedding_curve`, `mem_frontier`: the curve is a simple closed curve on the frontier of the
  side.
* `strip_eq_iff`: a half collar as a periodic map of a strip.
* `not_isHalfCollar_cylinder`: a cylinder in three-dimensional space is not a half collar.
-/

namespace Published3.HalfCollarSanity

open Topology Set

variable {X : Type*} [TopologicalSpace X] {γ : Circle → X} {F : Set X}
  {c : Circle × unitInterval → X}

/-- The curve is a simple closed curve. -/
theorem isEmbedding_curve (h : IsHalfCollar γ F c) : IsEmbedding γ := by
  have h1 : γ = c ∘ fun z => (z, 0) := funext fun z => (h.apply_zero z).symm
  rw [h1]
  exact h.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The curve lies on the frontier of the side. -/
theorem mem_frontier (h : IsHalfCollar γ F c) (z : Circle) : γ z ∈ frontier F := by
  refine ⟨?_, fun h' => h.notMem z (interior_subset h')⟩
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have h1 : Filter.Tendsto (fun t => c (z, t)) (𝓝[>] 0) (𝓝 (γ z)) := by
    rw [← h.apply_zero z]
    exact (h.isEmbedding.continuous.comp (Continuous.prodMk_right z)).continuousAt.mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using h.mem z t ht

/-- A half collar is a map of the strip `ℝ × [0, 1]` of period one that is injective up to this
period. -/
theorem strip_eq_iff (h : IsHalfCollar γ F c) (x y : ℝ) (t u : unitInterval) :
    c (Circle.exp (2 * Real.pi * x), t) = c (Circle.exp (2 * Real.pi * y), u) ↔
      (∃ n : ℤ, x = y + n) ∧ t = u := by
  rw [h.isEmbedding.injective.eq_iff, Prod.mk.injEq, Circle.exp_eq_exp]
  refine and_congr_left' (exists_congr fun n => ?_)
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← mul_right_inj' h2 (b := x)]
  constructor <;> intro h3 <;> linarith

/-- For a curve in a surface and the side `F` of all points off the curve, in particular for a
boundary circle of the surface, the conditions on `F` hold for every collar: what remains is an
embedded annulus that ends on the curve and has an open interior. -/
theorem isHalfCollar_compl_range_iff : IsHalfCollar γ (range γ)ᶜ c ↔
    IsEmbedding c ∧ (∀ z, c (z, 0) = γ z) ∧ IsOpen (c '' {p | 0 < p.2 ∧ p.2 < 1}) := by
  refine ⟨fun h => ⟨h.isEmbedding, h.apply_zero, h.isOpen_image⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun z h => h (mem_range_self z), fun z t ht => ?_, h3⟩⟩
  rintro ⟨w, hw⟩
  rw [← h2, h1.injective.eq_iff, Prod.mk.injEq] at hw
  exact ht.ne hw.2

/-- The part of a two-sided collar with the heights in `[0, 1]` is a half collar on the side of the
points of positive height. -/
theorem isHalfCollar_bicollar {f : C(Circle, X)} (C : f.Bicollar) :
    IsHalfCollar f (C.toFun '' {p | 0 < p.2}) fun p => C.toFun (p.1, p.2) := by
  refine ⟨C.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal),
    fun z => C.zero z, ?_, fun z t ht => ⟨(z, t), ht, rfl⟩, ?_⟩
  · rintro z ⟨p, hp, h⟩
    rw [← C.zero, C.isOpenEmbedding.injective.eq_iff] at h
    rw [mem_ofPred_eq, h] at hp
    exact lt_irrefl _ hp
  · have h : (fun p : Circle × unitInterval => C.toFun (p.1, p.2)) '' {p | 0 < p.2 ∧ p.2 < 1} =
        C.toFun '' {p | 0 < p.2 ∧ p.2 < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2), hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, ⟨p.2, hp.1.le, hp.2.le⟩), hp, rfl⟩
    rw [h]
    exact C.isOpenEmbedding.isOpenMap _
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))

/-- The circles of the radii `1 + a t` about the origin form a half collar of the unit circle. -/
theorem isHalfCollar_plane {a : ℝ} (ha : -1 < a) (ha0 : a ≠ 0) {F : Set ℂ}
    (h1 : ∀ w : ℂ, ‖w‖ = 1 → w ∉ F)
    (h2 : ∀ (w : ℂ) (t : ℝ), 0 < t → t ≤ 1 → ‖w‖ = 1 + a * t → w ∈ F) :
    IsHalfCollar (fun z : Circle => (z : ℂ)) F
      fun p => ((1 + a * (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) := by
  have hpos : ∀ t : unitInterval, 0 < 1 + a * (t : ℝ) := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, mul_zero, add_zero]
      exact one_pos
    · nlinarith [t.2.2]
  have hn : ∀ p : Circle × unitInterval,
      ‖((1 + a * (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ)‖ = 1 + a * (p.2 : ℝ) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hpos _).le]
  refine ⟨Topology.IsClosedEmbedding.isEmbedding
    (Continuous.isClosedEmbedding (by fun_prop) fun p p' h => ?_), fun z => by simp,
    fun z => h1 _ (Circle.norm_coe z), fun z t ht => h2 _ t ht t.2.2 (hn (z, t)), ?_⟩
  · have h3 := congrArg norm h
    rw [hn, hn] at h3
    have h4 : p.2 = p'.2 := Subtype.ext (mul_left_cancel₀ ha0 (add_left_cancel h3))
    rw [h4] at h
    exact Prod.ext (Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (hpos p'.2).ne') h)) h4
  · have h3 : (fun p : Circle × unitInterval => ((1 + a * (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ)) ''
        {p | 0 < p.2 ∧ p.2 < 1} = {w | 0 < (‖w‖ - 1) / a ∧ (‖w‖ - 1) / a < 1} := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_ofPred_eq, hn, add_sub_cancel_left, mul_div_cancel_left₀ _ ha0]
        exact hp
      · rintro ⟨h3, h4⟩
        have h5 : 1 + a * ((‖w‖ - 1) / a) = ‖w‖ := by
          field_simp
          ring
        let t : unitInterval := ⟨(‖w‖ - 1) / a, h3.le, h4.le⟩
        have h6 : 0 < ‖w‖ := (hpos t).trans_eq h5
        refine ⟨(⟨w / ‖w‖, ?_⟩, t), ⟨h3, h4⟩, ?_⟩
        · refine mem_sphere_zero_iff_norm.mpr ?_
          rw [norm_div, Complex.norm_real, norm_norm, div_self h6.ne']
        · dsimp only [t]
          rw [h5, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h6.ne')]
    rw [h3]
    exact isOpen_Ioo.preimage (f := fun w : ℂ => (‖w‖ - 1) / a) (by fun_prop)

/-- A half collar of the unit circle of the plane on the inside. -/
theorem isHalfCollar_inside : IsHalfCollar (fun z : Circle => (z : ℂ)) (Metric.ball 0 1)
    fun p => ((1 + -1 / 2 * (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) :=
  isHalfCollar_plane (by norm_num) (by norm_num) (fun w hw => by simp [hw]) fun w t h0 _ hw => by
    rw [mem_ball_zero_iff, hw]
    linarith

/-- A half collar of the unit circle of the plane on the outside. -/
theorem isHalfCollar_outside : IsHalfCollar (fun z : Circle => (z : ℂ)) (Metric.closedBall 0 1)ᶜ
    fun p => ((1 + 1 * (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) :=
  isHalfCollar_plane (by norm_num) one_ne_zero (fun w hw => by simp [hw]) fun w t h0 _ hw => by
    rw [mem_compl_iff, mem_closedBall_zero_iff, hw]
    linarith

/-- A cylinder in three-dimensional space is not a half collar of its boundary circle. -/
theorem not_isHalfCollar_cylinder (F : Set (ℂ × ℝ)) :
    ¬ IsHalfCollar (fun z : Circle => ((z : ℂ), (0 : ℝ))) F fun p => ((p.1 : ℂ), (p.2 : ℝ)) := by
  intro h
  have h1 := h.isOpen_image.preimage (f := fun s : ℝ => ((1 + s : ℂ), (1 / 2 : ℝ))) (by fun_prop)
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.mp h1 0
    ⟨(1, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨by simp [← Subtype.coe_lt_coe], by
      simp [← Subtype.coe_lt_coe]; norm_num⟩, by simp⟩
  obtain ⟨p, -, h3⟩ := h2 (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith)]
    linarith)
  have h4 := congrArg (fun q : ℂ × ℝ => ‖q.1‖) h3
  dsimp only at h4
  have h5 : ‖(1 + ((ε / 2 : ℝ) : ℂ))‖ = 1 + ε / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [Circle.norm_coe, h5] at h4
  linarith

end Published3.HalfCollarSanity
