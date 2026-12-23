/-
Tests for bicollars between two pieces.
-/
import Canon.Manifold3.OrientedRegluing
import Canon.Published2.Bicollars.Between
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.NhdsSet

/-!
# Tests for bicollars between two pieces

* The unit circle has a bicollar between the closed unit disc and the rest of the plane.
* A point of the bicollar lies in the first piece exactly if its level is at most zero, and in the
  second exactly if its level is at least zero.  So there is no bicollar if the two pieces are
  equal.
* If the first piece is the closure of the complement of the second, it is enough to say which
  levels lie in the second piece.
* Without the condition on the two sides it is a bicollar of the inclusion of the common part, as in
  `ContinuousMap.Bicollar`.
* The splittings in `Manifold3.IsOrientedRegluing` are the pairs of closed pieces that cover the
  space and have a compact intersection with such a bicollar.
-/

namespace Published2.BicollarsBetweenSanity

open Set Topology Bicollars

variable {X : Type*} [TopologicalSpace X] {P Q : Set X} {c : ↥(P ∩ Q) × ℝ → X}

/-- A point of the bicollar lies in the first piece exactly if its level is at most zero. -/
theorem mem_left_iff (h : IsBicollarBetween P Q c) (x : ↥(P ∩ Q)) (t : ℝ) : c (x, t) ∈ P ↔ t ≤ 0 := by
  refine ⟨fun hP => ?_, h.mem_left x t⟩
  by_contra! ht
  have h1 := h.apply_zero ⟨c (x, t), hP, h.mem_right x t ht.le⟩
  exact ht.ne (congrArg Prod.snd (h.isOpenEmbedding.injective h1))

/-- A point of the bicollar lies in the second piece exactly if its level is at least zero. -/
theorem mem_right_iff (h : IsBicollarBetween P Q c) (x : ↥(P ∩ Q)) (t : ℝ) :
    c (x, t) ∈ Q ↔ 0 ≤ t := by
  refine ⟨fun hQ => ?_, h.mem_right x t⟩
  by_contra! ht
  have h1 := h.apply_zero ⟨c (x, t), h.mem_left x t ht.le, hQ⟩
  exact ht.ne' (congrArg Prod.snd (h.isOpenEmbedding.injective h1))

/-- Two equal pieces have no bicollar, unless they are empty. -/
theorem not_isBicollarBetween_self (hP : P.Nonempty) (c : ↥(P ∩ P) × ℝ → X) :
    ¬ IsBicollarBetween P P c := by
  intro h
  obtain ⟨x, hx⟩ := hP
  have h1 := (mem_left_iff h ⟨x, hx, hx⟩ 1).1 (h.mem_right _ 1 zero_le_one)
  exact absurd h1 (by norm_num)

/-- The bicollar is a neighbourhood of the common part of the pieces. -/
theorem range_mem_nhdsSet (h : IsBicollarBetween P Q c) : range c ∈ 𝓝ˢ (P ∩ Q) :=
  h.isOpenEmbedding.isOpen_range.mem_nhdsSet.2 fun x hx => ⟨(⟨x, hx⟩, 0), h.apply_zero _⟩

/-- **The rim.** The points of `Q` that are not interior have a bicollar between the outside and `Q`
exactly if they have a product neighbourhood in which `Q` is the upper half. -/
theorem isBicollarBetween_rim {c : ↥(closure Qᶜ ∩ Q) × ℝ → X} :
    IsBicollarBetween (closure Qᶜ) Q c ↔
      IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧ ∀ x t, c (x, t) ∈ Q ↔ 0 ≤ t := by
  refine ⟨fun h => ⟨h.isOpenEmbedding, h.apply_zero, mem_right_iff h⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun x t ht => ?_, fun x t => (h3 x t).2⟩⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact subset_closure fun hQ => ht.not_ge ((h3 x t).1 hQ)
  · exact h2 x ▸ x.2.1

/-- The two-sided splittings of the library are the pairs of closed pieces with a compact common
part that has a bicollar. -/
theorem isTwoSidedSplitting_iff : Manifold3.IsTwoSidedSplitting P Q ↔
    IsClosed P ∧ IsClosed Q ∧ P ∪ Q = univ ∧ IsCompact (P ∩ Q) ∧
      ∃ c : ↥(P ∩ Q) × ℝ → X, IsBicollarBetween P Q c := by
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  refine exists_congr fun c => ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x => (h2 x).1,
    fun x t => ((h2 x).2 t).1.2, fun x t => ((h2 x).2 t).2.2⟩, fun h => ⟨h.isOpenEmbedding,
      fun x => ⟨h.apply_zero x, fun t => ⟨mem_left_iff h x t, mem_right_iff h x t⟩⟩⟩⟩

/-- A bicollar between `P` and `Q` is a bicollar of the inclusion of their common part, as in
`ContinuousMap.Bicollar`, whose levels below and above zero lie in `P` and in `Q`. -/
theorem isBicollarBetween_iff_exists_bicollar : IsBicollarBetween P Q c ↔
    (∃ B : (⟨_, continuous_subtype_val⟩ : C(↥(P ∩ Q), X)).Bicollar, ⇑B.toFun = c) ∧
      (∀ x t, t ≤ 0 → c (x, t) ∈ P) ∧ ∀ x t, 0 ≤ t → c (x, t) ∈ Q := by
  refine ⟨fun h => ⟨⟨⟨⟨c, h.isOpenEmbedding.continuous⟩, h.isOpenEmbedding, h.apply_zero⟩, rfl⟩,
    h.mem_left, h.mem_right⟩, ?_⟩
  rintro ⟨⟨B, rfl⟩, hP, hQ⟩
  exact ⟨B.isOpenEmbedding, B.zero, hP, hQ⟩

/-- Radial dilation is a bicollar of the unit circle between the inside and the outside. -/
theorem isBicollarBetween_circle :
    IsBicollarBetween (Metric.closedBall (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)ᶜ
      fun p => Real.exp p.2 * p.1 := by
  have h1 : ∀ x : ↥(Metric.closedBall (0 : ℂ) 1 ∩ (Metric.ball (0 : ℂ) 1)ᶜ), ‖(x : ℂ)‖ = 1 :=
    fun x => le_antisymm (by simpa using x.2.1) (by simpa using x.2.2)
  have h2 : ∀ x : ↥(Metric.closedBall (0 : ℂ) 1 ∩ (Metric.ball (0 : ℂ) 1)ᶜ), ∀ t : ℝ,
      ‖(Real.exp t * x : ℂ)‖ = Real.exp t := fun x t => by simp [h1 x, -Complex.ofReal_exp]
  have h3 : ∀ z : ({0}ᶜ : Set ℂ), ‖(z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
  let e : ↥(Metric.closedBall (0 : ℂ) 1 ∩ (Metric.ball (0 : ℂ) 1)ᶜ) × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
    { toFun := fun p => ⟨Real.exp p.2 * p.1, fun h => (Real.exp_pos p.2).ne'
        ((h2 p.1 p.2).symm.trans (norm_eq_zero.2 h))⟩
      invFun := fun z => (⟨z / ‖(z : ℂ)‖, by simp [h3 z]⟩, Real.log ‖(z : ℂ)‖)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [h2]
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos p.2).ne')
        · simp only [h2, Real.log_exp]
      right_inv := fun z => Subtype.ext <| by
        simp only [Real.exp_log (norm_pos_iff.2 z.2)]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h3 z))
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
        · exact continuous_subtype_val.div (by fun_prop) fun z => Complex.ofReal_ne_zero.2 (h3 z)
        · exact Continuous.log (by fun_prop) h3 }
  refine ⟨isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    fun x => by simp, fun x t ht => ?_, fun x t ht h => ?_⟩
  · exact mem_closedBall_zero_iff.2 ((h2 x t).trans_le (Real.exp_le_one_iff.2 ht))
  · exact ((Real.one_le_exp ht).trans_eq (h2 x t).symm).not_gt (mem_ball_zero_iff.1 h)

end Published2.BicollarsBetweenSanity
