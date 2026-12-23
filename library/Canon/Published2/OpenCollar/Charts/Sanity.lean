import Canon.Published2.OpenCollar.Charts
import Canon.TopManifold.Basic

/-!
# Tests for the charts of a manifold with an external open collar

An extended chart is the given one on the manifold, and on the collar its coordinate of index `0`
is minus the distance from the boundary. The half-space with its collar is the region `-1 < y₀`. A
manifold with boundary together with its collar has no boundary, as the source notes, and is a
manifold.
-/

namespace Published2.OpenCollarTests

open OpenCollar TopManifold Set
open scoped Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- On the manifold itself an extended chart is the given one. -/
theorem extendChart_inclusion (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (x : M) :
    extendChart Φ ((homotopyEquiv n M).symm x) = (Φ x).1 := by
  change (Φ x).1 - (0 : ℝ) • _ = _
  rw [zero_smul, sub_zero]

/-- On the collar the coordinate of index `0` of an extended chart is minus the distance from the
boundary, and the other coordinates are those of the boundary point. -/
theorem extendChart_collar (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M}
    (hx : x ∈ boundary n M) (hΦ : x ∈ Φ.source) {t : ℝ} (ht : t ∈ Ico 0 1) (i : Fin n) :
    extendChart Φ ⟨(x, t), Or.inr ⟨hx, ht⟩⟩ i = if i = 0 then -t else (Φ x).1 i := by
  change ((Φ x).1 - t • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) i = _
  rcases eq_or_ne i 0 with rfl | hi
  · simp [(mem_boundary_iff_of_mem_source Φ hΦ).1 hx]
  · simp [hi]

/-- The closed half-space `0 ≤ y₀` with an external open collar is the region `-1 < y₀`. -/
theorem extendChart_halfSpace :
    (extendChart (OpenPartialHomeomorph.refl (EuclideanHalfSpace n))).source = univ ∧
      (extendChart (OpenPartialHomeomorph.refl (EuclideanHalfSpace n))).target =
        {y | -1 < y 0} :=
  ⟨rfl, ext fun _ => and_iff_left trivial⟩

variable [ChartedSpace (EuclideanHalfSpace n) M]

/-- The charts of the atlas send the manifold itself into the half-space `0 ≤ y₀`. -/
theorem nonneg_of_mem_atlas
    {e : OpenPartialHomeomorph (withOpenCollar n M) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ (chartedSpace n M).atlas) (x : M) : 0 ≤ e ((homotopyEquiv n M).symm x) 0 := by
  obtain ⟨Φ, -, rfl⟩ := he
  rw [extendChart_inclusion]
  exact (Φ x).2

/-- A manifold with boundary together with an external open collar has empty boundary. -/
theorem boundary_withOpenCollar : boundary n (withOpenCollar n M) = ∅ :=
  let _ := chartedSpace n M
  boundary_eq_empty_of_chartedSpace

/-- A manifold with boundary together with an external open collar is a manifold. -/
theorem isTopologicalManifold_withOpenCollar [T2Space M] [SecondCountableTopology M] :
    IsTopologicalManifold n (withOpenCollar n M) :=
  let _ := chartedSpace n M
  ⟨inferInstance, inferInstance, fun x => Or.inl ⟨chartAt _ x, mem_chart_source _ x⟩⟩

end Published2.OpenCollarTests
