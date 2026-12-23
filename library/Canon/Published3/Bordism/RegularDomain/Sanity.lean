/-
Tests for regular domains.
-/
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Links3.Manifold.EmbeddedDomain
import Canon.Lemmas.Links3.Manifold.EmbeddedRange
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Published2.RegularDomain.Basic.Sanity
import Canon.Published3.Bordism.BallRemoved
import Canon.Published3.Bordism.RegularDomain

/-!
# Tests for regular domains

* In a manifold without boundary these are the regular domains of `Published2.IsRegularDomain`,
  which asks for charts of the ambient manifold.
* A manifold with boundary is a regular domain of itself, and the image of a closed embedding of a
  manifold with boundary of the same dimension is a regular domain.  So a compact oriented manifold
  stays one when an open ball is cut out.
* The closed unit ball is a regular domain; the open unit ball, a point, a quadrant, and an interval
  without one of its end points are none.
* The topological interior and boundary of the image of a bordism in a manifold without boundary are
  the interior and the boundary of the bordism.
-/

namespace Published3.RegularDomainSanity

open Set Filter Topology Function
open scoped Manifold ContDiff

section General

variable {n : ℕ} [NeZero n] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

/-- **Property.**  The image of a closed embedding of a manifold with boundary of the same dimension
is a regular domain. -/
theorem isRegularDomain_range {ι : N → X} (hι : Manifold.IsEmbeddedSubmanifold (𝓡∂ n) I ι)
    (hc : IsClosed (range ι)) : IsRegularDomain I (range ι) :=
  let ⟨c, hm, h, _⟩ := exists_isEmbeddedSubmanifold_range hι
  ⟨hc, c, hm, h⟩

/-- **Value.**  A manifold with boundary is a regular domain of itself. -/
theorem isRegularDomain_univ : IsRegularDomain (𝓡∂ n) (univ : Set N) := by
  rw [← range_id]
  exact isRegularDomain_range isEmbeddedSubmanifold_id (range_id ▸ isClosed_univ)

end General

/-- **Counterexample.**  An interval without one of its end points is not closed in the interval. -/
theorem not_isRegularDomain_interval :
    ¬ IsRegularDomain (𝓡∂ 1) ({⊥}ᶜ : Set (Icc (0 : ℝ) 1)) := fun h => by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain h1 | h1 := isClopen_iff.1 ⟨h.1, isOpen_compl_singleton⟩
  · exact h1.subset fun h2 : (⊤ : Icc (0 : ℝ) 1) = ⊥ => zero_ne_one (congrArg Subtype.val h2).symm
  · exact h1.ge (mem_univ ⊥) rfl

section Boundaryless

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]

/-- **Link.**  A subset of a manifold without boundary is a regular domain exactly when it is closed
and has the form of a half-space in suitable charts. -/
theorem isRegularDomain_iff {P : Set X} :
    IsRegularDomain (𝓡 n) P ↔ Published2.IsRegularDomain n P := by
  constructor
  · rintro ⟨hc, _, _, h⟩
    refine ⟨hc, fun x hx => ?_⟩
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡∂ n) (𝓡 n) (Subtype.val : P → X) ⟨x, hx⟩
    have hi : Injective L.toLinearMap := h.injective_mfderiv _
    have hL : Bijective L.toLinearMap := ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    obtain ⟨e, he, hw, hP⟩ := Manifold.exists_mem_maximalAtlas_mem_range_iff h.contMDiff
      h.isEmbedding (w := ⟨x, hx⟩) hL
    exact ⟨e, hw, he, by simp, fun y hy => by simpa using hP y hy⟩
  · exact fun h => ⟨h.1, h.chartedSpace, Published2.IsRegularDomain.Sanity.isManifold h,
      Published2.IsRegularDomain.Sanity.isEmbeddedSubmanifold_val h⟩

/-- **Value.**  The closed unit ball is a regular domain of Euclidean space. -/
theorem isRegularDomain_closedBall :
    IsRegularDomain (𝓡 n) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isRegularDomain_iff.2 Published2.IsRegularDomain.Sanity.isRegularDomain_closedBall

/-- **Counterexample.**  The open unit ball is not closed. -/
theorem not_isRegularDomain_ball :
    ¬ IsRegularDomain (𝓡 n) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun h =>
  Published2.IsRegularDomain.Sanity.not_isRegularDomain_ball (isRegularDomain_iff.1 h)

/-- **Counterexample.**  A point has smaller dimension. -/
theorem not_isRegularDomain_singleton (x : EuclideanSpace ℝ (Fin n)) :
    ¬ IsRegularDomain (𝓡 n) ({x} : Set (EuclideanSpace ℝ (Fin n))) := fun h =>
  Published2.IsRegularDomain.Sanity.not_isRegularDomain_singleton x (isRegularDomain_iff.1 h)

/-- **Counterexample.**  A quadrant of the plane has a corner. -/
theorem not_isRegularDomain_quadrant :
    ¬ IsRegularDomain (𝓡 2) {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := fun h =>
  Published2.IsRegularDomain.Sanity.not_isRegularDomain_quadrant (isRegularDomain_iff.1 h)

end Boundaryless

section Bordism

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N} {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {o : Manifold.Orientation I X}
  {ι : W.carrier → X}

/-- **Link.**  A bordism that is a domain of an oriented manifold is a regular domain. -/
theorem isRegularDomain_of_isDomain [T2Space X] (h : BordismB.IsDomain o W ι) :
    IsRegularDomain I (range ι) := by
  obtain ⟨hinj, hι, -, ho⟩ := h
  have hc := hι.continuous.isClosedEmbedding hinj
  refine isRegularDomain_range ⟨hc.isEmbedding, hι, fun w => ?_⟩ hc.isClosed_range
  obtain ⟨A, hA, -⟩ := ho w
  rw [show ⇑(mfderiv (𝓡∂ (m + 1)) I ι w) = A from funext fun v => (hA v).symm]
  exact A.injective

/-- **Value.**  What remains of a compact oriented manifold, possibly with boundary, when an open
ball is cut out. -/
theorem isRegularDomain_compl_ball {W : BordismB (BordismB.ClosedOrientedManifold.empty m) N}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    {V : BordismB (BordismB.ClosedOrientedManifold.sphere m) N} {ι : V.carrier → W.carrier}
    (h : IsBallCutOut W b V ι) : IsRegularDomain (𝓡∂ (m + 1)) (b '' Metric.ball 0 1)ᶜ :=
  h.2.1.2 ▸ isRegularDomain_of_isDomain h.2.1.1

variable [BoundarylessManifold I X]

/-- **Property.**  The topological interior of a regular domain of a manifold without boundary
consists of its interior points as a manifold. -/
theorem interior_eq (h : BordismB.IsDomain o W ι) :
    interior (range ι) = ι '' (𝓡∂ (m + 1)).interior W.carrier := by
  ext x
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := mem_of_mem_nhds hx
    refine ⟨w, ?_, rfl⟩
    by_contra hw
    exact absurd (((h.isLocalDiffeomorphAt hx).isBoundaryPoint_iff (by simp)).1
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_left hw))
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        BoundarylessManifold.isInteriorPoint)
  · rintro ⟨w, hw, rfl⟩
    exact ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.2.2.2 w).isLocalDiffeomorphAt
      hw (Eventually.of_forall h.2.1)).range_mem_nhds

/-- **Property.**  The topological boundary of a regular domain of a Hausdorff manifold without
boundary is its boundary as a manifold. -/
theorem frontier_eq [T2Space X] (h : BordismB.IsDomain o W ι) :
    frontier (range ι) = ι '' (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [frontier, (isCompact_range h.2.1.continuous).isClosed.closure_eq, interior_eq h,
    ← (𝓡∂ (m + 1)).compl_interior, image_compl_eq_range_sdiff_image h.1]

end Bordism

end Published3.RegularDomainSanity
