import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.ConeAngle
import Canon.Lemmas.Links2.SmoothBall
import Canon.Published2.ConeSingularLocus

/-!
# Tests for the singular locus of a hyperbolic cone manifold

* In a cone manifold with given cone angles along a link the singular locus is the part of the link
  where the cone angle is not `2π`: the whole link if it is `2π` nowhere.
* Hyperbolic space has no singular points; those of a hyperbolic cone are the points of its axis,
  unless the cone angle is `2π`.
* The singular locus is closed, it is locally a geodesic, and isometries preserve it.
-/

namespace Published2.ConeManifoldTest

open ConeManifold Hyperbolic Metric Real

variable {Y : Type*} [MetricSpace Y] {L : Set Y} {α : Y → ℝ}

/-- Property.  In a cone manifold with the cone angles `α` along `L` the singular points are the
points of `L` with a cone angle different from `2π`. -/
theorem mem_singularLocus_iff (h : IsConeManifold Y L α) {y : Y} :
    y ∈ singularLocus Y ↔ y ∈ L ∧ α y ≠ 2 * π := by
  constructor
  · intro hy
    have hL : y ∈ L := by_contra fun hL => hy (h.1 y hL)
    refine ⟨hL, fun hα => hy ?_⟩
    have hc := (h.2 y hL).2
    rw [hα] at hc
    exact ConeModel.HasConeChart.hasSmoothChart hc
  · rintro ⟨hL, hα⟩ hs
    exact hα (ConeModel.eq_two_pi_of_charts (h.2 y hL).1 hL (h.2 y hL).2 hs)

/-- Property.  The singular locus of a cone manifold without cone angle `2π` is the link along which
the cone angles are given. -/
theorem singularLocus_eq (h : IsConeManifold Y L α) (hα : ∀ y ∈ L, α y ≠ 2 * π) :
    singularLocus Y = L :=
  Set.ext fun _ => (mem_singularLocus_iff h).trans ⟨fun hy => hy.1, fun hy => ⟨hy, hα _ hy⟩⟩

/-- Value.  Hyperbolic space has no singular points. -/
theorem singularLocus_upperHalfSpace : singularLocus UpperHalfSpace = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy =>
    hy ⟨1, one_pos, id, fun _ _ _ _ => rfl, Set.image_id _⟩

/-- The hyperbolic cone of cone angle `β` has this cone angle along its axis. -/
theorem isConeManifold_coneSpace {β : ℝ} [Fact (0 < β)] :
    IsConeManifold (ConeSpace β) (ConeSpace.axis β) fun _ => β :=
  ⟨fun p hp => ConeSpace.exists_smooth_chart p hp,
    fun p _ => ⟨Fact.out, ConeSpace.exists_cone_chart p⟩⟩

/-- Value.  The singular points of a hyperbolic cone are the points of its axis. -/
theorem singularLocus_coneSpace {β : ℝ} [Fact (0 < β)] (h : β ≠ 2 * π) :
    singularLocus (ConeSpace β) = ConeSpace.axis β :=
  singularLocus_eq isConeManifold_coneSpace fun _ _ => h

/-- Value.  The hyperbolic cone of cone angle `2π` has no singular points. -/
theorem singularLocus_coneSpace_two_pi [Fact (0 < 2 * π)] : singularLocus (ConeSpace (2 * π)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy =>
    ((mem_singularLocus_iff isConeManifold_coneSpace).1 hy).2 rfl

/-- Property.  The singular locus is closed. -/
theorem isClosed_singularLocus : IsClosed (singularLocus Y) := by
  refine isOpen_compl_iff.1 (isOpen_iff.2 fun y hy => ?_)
  obtain ⟨ε, hε, f, hf, hf'⟩ := not_not.1 hy
  refine ⟨ε, hε, fun a ha h => h ?_⟩
  obtain ⟨δ, hδ, h1, h2⟩ := exists_smaller_ball hf hf' ha
  exact ⟨δ, hδ, f, h1, h2⟩

/-- Property.  An isometry maps the singular locus onto the singular locus. -/
theorem apply_mem_singularLocus_iff {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z) {y : Y} :
    e y ∈ singularLocus Z ↔ y ∈ singularLocus Y := by
  refine not_congr ⟨fun h => ConeModel.HasSmoothChart.of_isometryEquiv e.symm h,
    fun h => ConeModel.HasSmoothChart.of_isometryEquiv e ?_⟩
  rw [e.symm_apply_apply]
  exact h

/-- Property.  The singular locus of a cone manifold is locally a geodesic. -/
theorem exists_geodesic (h : IsConeManifold Y L α) (hα : ∀ y ∈ L, α y ≠ 2 * π) {y : Y}
    (hy : y ∈ singularLocus Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → Y, γ 0 = y ∧
      (∀ s ∈ Set.Ioo (-ε) ε, ∀ s' ∈ Set.Ioo (-ε) ε, dist (γ s) (γ s') = |s - s'|) ∧
      γ '' Set.Ioo (-ε) ε = singularLocus Y ∩ ball y ε := by
  rw [singularLocus_eq h hα] at hy ⊢
  exact ConeModel.HasConeChart.exists_geodesic hy (h.2 y hy).2

end Published2.ConeManifoldTest
