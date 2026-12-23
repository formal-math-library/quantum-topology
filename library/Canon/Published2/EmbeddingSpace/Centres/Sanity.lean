import Canon.Published2.EmbeddingSpace.Centres
import Canon.Published2.EmbeddingSpace.Sanity

/-!
# Tests for the centres of embedded discs
-/

namespace Published2.EmbeddingSpace.CentresSanity

open Published2.EmbeddingSpace Published2.EmbeddingSpace.Sanity Topology
open Manifold (Orientation)

variable {n : ℕ} {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃}
  {N M M' : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  [TopologicalSpace M'] [ChartedSpace H₃ M'] [IsManifold I₃ 1 M']
  {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M} {oM' : Orientation I₃ M'}

/-- An embedding of `M` in `M'` carries the centres of discs in `M` to those of their images. -/
theorem centres_pushforward (p : N) (g : EmbeddingSpace Unit oM oM') (e : EmbeddingSpace K oN oM)
    (k : K) : (centres p (pushforward g e)).1 k = g.1 ((), (centres p e).1 k) :=
  rfl

/-- To leave out discs is to leave out their centres. -/
theorem centres_select [DiscreteTopology K] [DiscreteTopology L] (p : N) (ι : L ↪ K)
    (e : EmbeddingSpace K oN oM) (l : L) : (centres p (select ι e)).1 l = (centres p e).1 (ι l) :=
  rfl

/-- The translation of `ℝⁿ` by `v` takes the point `p` to `v + p`. -/
theorem centres_translation (v p : EuclideanSpace ℝ (Fin n)) :
    (centres p ⟨⟨_, (translation_spec v).1.continuous⟩, translation_spec v⟩).1 () = v + p :=
  rfl

/-- The centre of the unit ball. -/
def zero (n : ℕ) : unitBall n :=
  ⟨0, Metric.mem_ball_self one_pos⟩

/-- Every configuration of finitely many points of `ℝⁿ` consists of the centres of disjoint discs.
-/
theorem exists_centres_eq [Finite K] [DiscreteTopology K]
    (c : TopCat.configurationSpace K (EuclideanSpace ℝ (Fin n))) :
    ∃ e : EmbeddingSpace K ((Orientation.euclidean n).restrictOpens (unitBall n))
      (Orientation.euclidean n), centres (zero n) e = c := by
  have hc (q : K × K) : ∀ᶠ r in 𝓝[>] 0, q.1 ≠ q.2 → 2 * r ≤ dist (c.1 q.1) (c.1 q.2) := by
    by_cases hq : q.1 = q.2
    · exact .of_forall fun _ h => absurd hq h
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 (c.2.ne hq)))] with r hr _
    linarith [hr.2]
  obtain ⟨r, h, hr⟩ := ((Filter.eventually_all.2 hc).and self_mem_nhdsWithin).exists
  have he := isOrientedEmbedding_roundDiscs hr fun k l => h (k, l)
  refine ⟨⟨⟨_, he.1.continuous⟩, he⟩, Subtype.ext (funext fun k => ?_)⟩
  exact (congrArg (c.1 k + ·) (smul_zero r)).trans (add_zero _)

end Published2.EmbeddingSpace.CentresSanity
