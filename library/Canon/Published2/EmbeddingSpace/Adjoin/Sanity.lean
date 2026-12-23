import Canon.Published2.EmbeddingSpace.Adjoin
import Canon.Published2.EmbeddingSpace.Centres.Sanity

/-!
# Tests for the stabilisation map
-/

namespace Published2.EmbeddingSpace.AdjoinSanity

open Published2.EmbeddingSpace Published2.EmbeddingSpace.Sanity CentresSanity
open Manifold (Orientation)

variable {n : ℕ} {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃}
  {N M M' : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  [TopologicalSpace M'] [ChartedSpace H₃ M'] [IsManifold I₃ 1 M']
  {K L : Type*} [TopologicalSpace K] [TopologicalSpace L] [DiscreteTopology K] [DiscreteTopology L]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M} {oM' : Orientation I₃ M'}
  (g : EmbeddingSpace Unit oM oM') (d : EmbeddingSpace L oN oM')
  (h : Disjoint (Set.range g.1) (Set.range d.1)) (e : EmbeddingSpace K oN oM)

/-- The old discs are pushed aside. -/
theorem select_inl_adjoin : select .inl (adjoin g d h e) = pushforward g e :=
  rfl

/-- The new discs are those of `d`. -/
theorem select_inr_adjoin : select .inr (adjoin g d h e) = d :=
  rfl

omit [DiscreteTopology L] in
/-- The centres of the discs after new discs have been added. -/
theorem centres_adjoin (p : N) : (centres p (adjoin g d h e)).1 =
    Sum.elim (fun k => g.1 ((), (centres p e).1 k)) (centres p d).1 := by
  ext (k | l) <;> rfl

/-- When nothing is added to a line in the line, the line is pushed aside. -/
theorem adjoin_line (g e : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1))
    (d : EmbeddingSpace Empty (Orientation.euclidean 1) (Orientation.euclidean 1))
    (h : Disjoint (Set.range g.1) (Set.range d.1)) (x : EuclideanSpace ℝ (Fin 1)) :
    (adjoin g d h e).1 (.inl (), x) = g.1 ((), e.1 ((), x)) :=
  rfl

/-- The ball of radius one around the point `c` of `ℝⁿ`. -/
noncomputable def roundDisc (c : EuclideanSpace ℝ (Fin n)) : EmbeddingSpace Unit
    ((Orientation.euclidean n).restrictOpens (unitBall n)) (Orientation.euclidean n) :=
  have h := isOrientedEmbedding_roundDiscs (K := Unit) one_pos (c := fun _ => c)
    fun _ _ h => absurd rfl h
  ⟨⟨_, h.1.continuous⟩, h⟩

/-- Its points. -/
theorem range_roundDisc (c : EuclideanSpace ℝ (Fin n)) :
    Set.range (roundDisc c).1 = Metric.ball c 1 := by
  ext x
  constructor
  · rintro ⟨⟨_, y⟩, rfl⟩
    change c + (1 : ℝ) • y.1 ∈ _
    simpa using mem_ball_zero_iff.1 y.2
  · intro hx
    refine ⟨((), ⟨x - c, ?_⟩), ?_⟩
    · exact mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hx)
    · exact (congrArg (c + ·) (one_smul ℝ _)).trans (add_sub_cancel c x)

/-- The disc around `c` can be added to discs in the unit ball when `c` is far enough from zero. -/
theorem disjoint_roundDisc {c : EuclideanSpace ℝ (Fin n)} (hc : 2 ≤ ‖c‖) :
    Disjoint (Set.range (roundDisc 0).1) (Set.range (roundDisc c).1) := by
  rw [range_roundDisc, range_roundDisc]
  exact Metric.ball_disjoint_ball (by rw [dist_zero_left]; linarith)

/-- The points of the discs, once the disc around `c` has been added to discs in the unit ball. -/
theorem range_adjoin_roundDisc {c : EuclideanSpace ℝ (Fin n)} (hc : 2 ≤ ‖c‖)
    (e : EmbeddingSpace K ((Orientation.euclidean n).restrictOpens (unitBall n))
      ((Orientation.euclidean n).restrictOpens (unitBall n))) :
    Set.range (adjoin (roundDisc 0) (roundDisc c) (disjoint_roundDisc hc) e).1 =
      Subtype.val '' Set.range e.1 ∪ Metric.ball c 1 := by
  change Set.range (Sum.elim (pushforward (roundDisc 0) e).1 (roundDisc c).1 ∘
    Homeomorph.sumProdDistrib) = _
  rw [EquivLike.range_comp, Set.Sum.elim_range, range_roundDisc, ← Set.range_comp]
  refine congrArg (Set.range · ∪ _) (funext fun x => ?_)
  exact (zero_add _).trans (one_smul ℝ _)

end Published2.EmbeddingSpace.AdjoinSanity
