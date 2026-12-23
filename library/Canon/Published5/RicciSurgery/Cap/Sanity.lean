/-
Tests of caps.
-/
import Canon.Lemmas.Published5.ConcentricNeck
import Canon.Lemmas.Published5.ProjectiveCore
import Canon.Lemmas.Published5.StandardCap
import Canon.Published5.RicciSurgery.Cap
import Canon.Published5.RicciSurgery.Neck.Sanity

/-!
# Tests for `Published5.RicciSurgery.IsCap`
-/

namespace Published5.RicciSurgery.IsCap

open scoped Manifold ContDiff
open Metric Riemannian Set

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε : ℝ} {g : RiemannianMetric 3 M} {x : M} {V : Set M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- The core of a cap is compact. -/
theorem isCompact_core (h : IsCap ε g x V e) : IsCompact V := by
  rcases h.isCore with ⟨⟨f⟩⟩ | ⟨π, hπ, rfl, -⟩
  · have := f.symm.surjective.range_eq ▸ isCompact_range f.symm.continuous
    exact isCompact_iff_isCompact_univ.2 this
  · exact isCompact_range hπ

/-- The interior of the core does not meet the neck. -/
theorem disjoint_interior (h : IsCap ε g x V e) : Disjoint (interior V) e.source :=
  disjoint_left.2 fun _ hy hy' =>
    (h.inter_closure.subset ⟨interior_subset hy, subset_closure hy'⟩).2 hy

/-- The point `x` does not lie in the neck. -/
theorem notMem_source (h : IsCap ε g x V e) : x ∉ e.source :=
  disjoint_left.1 h.disjoint_interior h.mem_interior

/-- A metric of constant curvature at most zero has no caps. -/
theorem not_of_hasConstantCurvature {κ : ℝ} (hg : HasConstantCurvature g κ) (hκ : κ ≤ 0) :
    ¬ IsCap ε g x V e := fun h =>
  let ⟨_, hz⟩ := h.exists_isNeck
  IsNeck.not_of_hasConstantCurvature hg hκ hz

/-- A standard cap is an `ε`-cap: the closed unit ball is a core. -/
theorem exists_of_isStandardCap {k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
    (hk : IsStandardCap k) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1) :
    ∃ e, IsCap ε k x (closedBall 0 1) e := by
  obtain ⟨z, e, hn, h, ho⟩ := exists_isNeck_around hk.eq_cylinder hε
  refine ⟨e, .inl ⟨.refl _⟩, ⟨z, hn⟩, h, ho, ?_⟩
  rw [interior_closedBall _ one_ne_zero]
  exact mem_ball_zero_iff.2 hx

/-- **A cap with a projective core.** Some metric of real projective three-space has a cap whose
core is the complement of an open ball, and this core is not a closed ball. -/
theorem exists_projectiveSpace (hε : 0 < ε) : ∃ (g : RiemannianMetric 3 (FinRealProjectiveSpace 3))
    (x : FinRealProjectiveSpace 3) (V : Set (FinRealProjectiveSpace 3))
    (e : OpenPartialHomeomorph (FinRealProjectiveSpace 3) (EuclideanSpace ℝ (Fin 3))),
    (∃ R, V = ((FinRealProjectiveSpace.affineChart 0).symm '' ball 0 R)ᶜ) ∧ IsCap ε g x V e ∧
      IsEmpty (V ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let ⟨g, x, e, h⟩ := exists_isCap_compl_chartBall hε
  ⟨g, x, _, e, ⟨_, rfl⟩, h, isEmpty_homeomorph_compl_chartBall _⟩

end Published5.RicciSurgery.IsCap
