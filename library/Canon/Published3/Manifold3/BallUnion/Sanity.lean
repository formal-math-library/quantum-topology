/-
Tests for disjoint unions of balls.
-/
import Canon.Published3.Manifold3.BallUnion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Tests: disjoint unions of balls

* The unit ball in a chart is a disjoint union of balls, so is the empty set and the union of two
  that do not meet.
* A disjoint union of balls is compact; if it is not empty it has interior points; if it is
  connected it is one ball.
* Two balls of space that touch in a point are no disjoint union of balls.
-/

namespace Published3.BallUnionSanity

open Metric Set Topology

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The image of the closed unit ball in an open copy of `ℝⁿ`. -/
theorem isDisjointUnionOfBalls_image (g : EuclideanSpace ℝ (Fin n) → M) (hg : IsOpenEmbedding g) :
    IsDisjointUnionOfBalls n (g '' closedBall 0 1) := by
  refine ⟨1, fun _ x => g x, fun _ => ⟨hg.isEmbedding.comp .subtypeVal, ?_⟩,
    fun i j h => absurd (Subsingleton.elim i j) h, ?_⟩
  · have : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => g x) ''
        {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1} = g '' ball 0 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, mem_ball_zero_iff.2 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
    rw [this]
    exact hg.isOpenMap _ isOpen_ball
  · rw [iUnion_const]
    ext y
    simp

/-- There may be no balls. -/
theorem isDisjointUnionOfBalls_empty : IsDisjointUnionOfBalls n (∅ : Set M) :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- Two disjoint sets of balls together. -/
theorem isDisjointUnionOfBalls_union {S T : Set M} (hS : IsDisjointUnionOfBalls n S)
    (hT : IsDisjointUnionOfBalls n T) (h : Disjoint S T) : IsDisjointUnionOfBalls n (S ∪ T) := by
  obtain ⟨k, f, hf, hfd, rfl⟩ := hS
  obtain ⟨l, g, hg, hgd, rfl⟩ := hT
  refine ⟨k + l, Fin.append f g, fun i => ?_, fun i j hij => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hf i
    · simpa using hg i
  · have hd : ∀ i j, Disjoint (range (f i)) (range (g j)) := fun i j =>
      h.mono (subset_iUnion (fun i => range (f i)) i) (subset_iUnion (fun i => range (g i)) j)
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · simpa using hfd (ne_of_apply_ne _ hij)
    · simpa using hd i j
    · simpa using (hd j i).symm
    · simpa using hgd (ne_of_apply_ne _ hij)
  · refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset (iUnion_subset fun i => ?_)
      (iUnion_subset fun i => ?_))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact (subset_iUnion (fun i => range (f i)) i).trans subset_union_left
      · rw [Fin.append_right]
        exact (subset_iUnion (fun i => range (g i)) i).trans subset_union_right
    · rw [← Fin.append_left f g i]
      exact subset_iUnion (fun i => range (Fin.append f g i)) (Fin.castAdd l i)
    · rw [← Fin.append_right f g i]
      exact subset_iUnion (fun i => range (Fin.append f g i)) (Fin.natAdd k i)

/-- A disjoint union of balls is compact. -/
theorem isCompact_of_isDisjointUnionOfBalls {S : Set M} (h : IsDisjointUnionOfBalls n S) :
    IsCompact S := by
  obtain ⟨k, f, hf, -, rfl⟩ := h
  exact isCompact_iUnion fun i => isCompact_range (hf i).1.continuous

/-- Unless it is empty it has interior points. -/
theorem interior_nonempty_of_isDisjointUnionOfBalls {S : Set M} (h : IsDisjointUnionOfBalls n S)
    (hS : S.Nonempty) : (interior S).Nonempty := by
  obtain ⟨k, f, hf, -, rfl⟩ := h
  obtain ⟨x, hx⟩ := hS
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  refine ⟨f i ⟨0, by simp⟩, mem_interior.2 ⟨_, ?_, (hf i).2, ⟨_, by simp, rfl⟩⟩⟩
  exact (image_subset_range _ _).trans (subset_iUnion (fun i => range (f i)) i)

/-- When it is connected it is a single ball. -/
theorem nonempty_homeomorph_of_isConnected [T2Space M] {S : Set M}
    (h : IsDisjointUnionOfBalls n S) (hS : IsConnected S) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ S) := by
  obtain ⟨k, f, hf, hd, rfl⟩ := h
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hc : ∀ j, IsClosed (range (f j)) := fun j => (isCompact_range (hf j).1.continuous).isClosed
  have hrest : IsClosed (⋃ j ∈ {j | j ≠ i}, range (f j)) :=
    (toFinite _).isClosed_biUnion fun j _ => hc j
  have hdisj : Disjoint (range (f i)) (⋃ j ∈ {j | j ≠ i}, range (f j)) :=
    disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  have hsub : ⋃ j, range (f j) ⊆ range (f i) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected _ _ (hc i) hrest
      (iUnion_subset fun j => ?_) (by rw [hdisj.inter_eq, inter_empty])).resolve_right
        fun h => disjoint_left.1 hdisj hi (h hx)
    by_cases hj : j = i
    · exact hj ▸ subset_union_left
    · exact (subset_biUnion_of_mem (u := fun j => range (f j)) hj).trans subset_union_right
  exact ⟨(hf i).1.toHomeomorph.trans (.setCongr ((subset_iUnion (fun j => range (f j)) i).antisymm
    hsub))⟩

/-- The closed unit ball of space without one point is connected. -/
theorem isPreconnected_closedBall_diff (q : EuclideanSpace ℝ (Fin 3)) :
    IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {q}) := by
  have hopen : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {q}ᶜ) := by
    by_cases hq : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    · have hc := (isConnected_compl_singleton_of_one_lt_rank (E := EuclideanSpace ℝ (Fin 3))
        (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]; norm_num)
        (Homeomorph.unitBall.symm ⟨q, hq⟩)).isPreconnected.image (fun x => Homeomorph.unitBall x)
          (Homeomorph.unitBall.continuous.continuousOn)
      convert hc.image (↑) continuous_subtype_val.continuousOn
      ext x
      constructor
      · rintro ⟨hx, hne⟩
        exact ⟨⟨x, hx⟩, ⟨Homeomorph.unitBall.symm ⟨x, hx⟩, fun e => hne (by simpa using e),
          by simp⟩, rfl⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨(Homeomorph.unitBall z).2, fun e => hz (by
          rw [mem_singleton_iff, Homeomorph.eq_symm_apply]
          exact Subtype.ext e)⟩
    · rw [inter_eq_left.2 (subset_compl_singleton_iff.2 hq)]
      exact isPreconnected_ball
  refine hopen.subset_closure (inter_subset_inter_left _ ball_subset_closedBall) ?_
  refine sdiff_subset.trans ?_
  rw [← closure_ball _ one_ne_zero]
  exact closure_minimal (((dense_compl_singleton q).open_subset_closure_inter isOpen_ball).trans
    subset_rfl) isClosed_closure

/-- The union of the two unit balls of space that touch in the origin. -/
theorem not_isDisjointUnionOfBalls_touching :
    ¬ IsDisjointUnionOfBalls 3 {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ^ 2 ≤ 2 * |x 0|} := by
  intro h
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ ^ 2 ≤ 2 * |x 0|}
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S := by simp [S]
  have hstar : StarConvex ℝ 0 S := starConvex_zero_iff.2 fun x hx t ht ht1 => by
    have hx' : ‖x‖ ^ 2 ≤ 2 * |x 0| := hx
    have h1 : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : |(t • x) 0| = t * |x 0| := by simp [abs_mul, abs_of_nonneg ht]
    show ‖t • x‖ ^ 2 ≤ 2 * |(t • x) 0|
    rw [h1, h2]
    nlinarith [mul_nonneg ht (sub_nonneg.2 ht1), sq_nonneg ‖x‖, mul_nonneg ht (abs_nonneg (x 0))]
  obtain ⟨e⟩ := nonempty_homeomorph_of_isConnected h (hstar.isPathConnected h0).isConnected
  have hq : IsPreconnected
      ({e.symm ⟨0, h0⟩}ᶜ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_closedBall_diff (e.symm ⟨0, h0⟩ : EuclideanSpace ℝ (Fin 3))
    ext x
    simp
  have hpos : ∀ s : ℝ, |s| = 1 → ∃ x ∈ ({e.symm ⟨0, h0⟩}ᶜ : Set (closedBall _ 1)),
      (e x : EuclideanSpace ℝ (Fin 3)) 0 = s := fun s hs => by
    have hx : EuclideanSpace.single 0 s ∈ S := by
      simp [S, hs]
    refine ⟨e.symm ⟨_, hx⟩, fun h => ?_, by simp⟩
    have := congrArg (fun y : S => (y : EuclideanSpace ℝ (Fin 3)) 0) (e.symm.injective h)
    simp at this
    simp [this] at hs
  obtain ⟨x, hx, hx1⟩ := hpos 1 (by simp)
  obtain ⟨y, hy, hy1⟩ := hpos (-1) (by simp)
  obtain ⟨z, hz, hz0⟩ := hq.intermediate_value hy hx
    (f := fun x => (e x : EuclideanSpace ℝ (Fin 3)) 0) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ by simp [hx1, hy1])
  have hzS : ‖(e z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ 2 * |(e z : EuclideanSpace ℝ (Fin 3)) 0| :=
    (e z).2
  have hz1 : (e z : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simpa [hz0] using hzS
  exact hz ((Homeomorph.eq_symm_apply e).2 (Subtype.ext hz1))

end Published3.BallUnionSanity
