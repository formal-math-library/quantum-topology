import Canon.Topology.Surface.MarkedSurface.Puncture
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for punctures of a marked surface

* On the closed half-plane `{x₀ ≥ 0}` a marked point is a puncture exactly when `x₀ > 0`: with the
  marked points `(1, 0)` and `(0, 0)`, the first is a puncture and the second, a boundary point, is
  not; an unmarked interior point is not a puncture either.
* On a surface without boundary (the plane, the sphere) the punctures are all the marked points.
* Punctures and marked boundary points partition the marked points; there are at most `|M|`
  punctures, and none when nothing is marked.
-/

noncomputable section

open scoped Manifold

open Set

namespace MarkedSurface.PunctureSanity

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A puncture is a marked point. -/
theorem IsPuncture.mem {M : Finset S} {p : S} (h : IsPuncture 𝓜 M p) : p ∈ M :=
  h.1

/-- A puncture is not on the boundary. -/
theorem IsPuncture.not_isBoundaryPoint {M : Finset S} {p : S} (h : IsPuncture 𝓜 M p) :
    ¬ 𝓜.IsBoundaryPoint p :=
  (𝓜.isInteriorPoint_iff_not_isBoundaryPoint p).1 h.2

/-- Each marked point is a puncture or lies on the boundary, and not both. -/
theorem isPuncture_xor_isBoundaryPoint {M : Finset S} {p : S} (hp : p ∈ M) :
    Xor' (IsPuncture 𝓜 M p) (𝓜.IsBoundaryPoint p) := by
  rcases 𝓜.isInteriorPoint_or_isBoundaryPoint p with h | h
  · exact Or.inl ⟨⟨hp, h⟩, (𝓜.isInteriorPoint_iff_not_isBoundaryPoint p).1 h⟩
  · exact Or.inr ⟨h, fun h' => (𝓜.isInteriorPoint_iff_not_isBoundaryPoint p).1 h'.2 h⟩

/-- The punctures form a subset of the marked points: there are at most `|M|` of them. -/
theorem ncard_isPuncture_le (M : Finset S) : {p | IsPuncture 𝓜 M p}.ncard ≤ M.card := by
  rw [← Set.ncard_coe_finset M]
  exact Set.ncard_le_ncard (fun p hp => hp.1) M.finite_toSet

/-- With no marked point there is no puncture. -/
theorem not_isPuncture_empty (p : S) : ¬ IsPuncture 𝓜 (∅ : Finset S) p := fun h =>
  absurd h.1 (Finset.notMem_empty p)

/-- Marking more points keeps the punctures. -/
theorem IsPuncture.mono {M N : Finset S} (hMN : M ⊆ N) {p : S} (h : IsPuncture 𝓜 M p) :
    IsPuncture 𝓜 N p :=
  ⟨hMN h.1, h.2⟩

/-- On a surface without boundary (a closed surface, a punctured sphere) every marked point is a
puncture. -/
theorem isPuncture_iff_mem_of_boundaryless [BoundarylessManifold 𝓜 S] (M : Finset S) (p : S) :
    IsPuncture 𝓜 M p ↔ p ∈ M :=
  ⟨fun h => h.1, fun h => ⟨h, BoundarylessManifold.isInteriorPoint⟩⟩

end General

section Sphere

/-- The unit sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- On the sphere with marked points, as on every closed surface, all marked points are
punctures. -/
theorem isPuncture_sphere_iff (M : Finset S2) (p : S2) : IsPuncture (𝓡 2) M p ↔ p ∈ M :=
  isPuncture_iff_mem_of_boundaryless (𝓡 2) M p

end Sphere

section HalfPlane

/-- The closed half-plane `{x₀ ≥ 0}`. -/
abbrev HalfPlane : Type := EuclideanHalfSpace 2

/-- A point of the closed half-plane is interior exactly when its first coordinate is positive. -/
theorem isInteriorPoint_halfPlane_iff (p : HalfPlane) :
    (𝓡∂ 2).IsInteriorPoint p ↔ 0 < p.1 0 := by
  change extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  simp [chartAt_self_eq]

/-- On the closed half-plane the punctures are the marked points off the boundary line. -/
theorem isPuncture_halfPlane_iff (M : Finset HalfPlane) (p : HalfPlane) :
    IsPuncture (𝓡∂ 2) M p ↔ p ∈ M ∧ 0 < p.1 0 := by
  rw [IsPuncture, isInteriorPoint_halfPlane_iff]

/-- The point `(1, 0)` of the half-plane. -/
def inner : HalfPlane := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The point `(2, 0)` of the half-plane. -/
def inner' : HalfPlane := ⟨EuclideanSpace.single 0 2, by simp⟩

/-- The origin, a boundary point of the half-plane. -/
def corner : HalfPlane := ⟨0, by simp⟩

/-- The half-plane with the marked points `(1, 0)` and `(0, 0)`. -/
def marks : Finset HalfPlane := by
  classical exact {inner, corner}

/-- The marked interior point `(1, 0)` is a puncture. -/
theorem isPuncture_inner : IsPuncture (𝓡∂ 2) marks inner := by
  rw [isPuncture_halfPlane_iff]
  exact ⟨by simp [marks], by simp [inner]⟩

/-- The marked boundary point `(0, 0)` is not a puncture. -/
theorem not_isPuncture_corner : ¬ IsPuncture (𝓡∂ 2) marks corner := by
  rw [isPuncture_halfPlane_iff]
  rintro ⟨-, h⟩
  simp [corner] at h

/-- The interior point `(2, 0)` is not marked, so it is not a puncture. -/
theorem not_isPuncture_inner' : ¬ IsPuncture (𝓡∂ 2) marks inner' := by
  rw [isPuncture_halfPlane_iff]
  rintro ⟨h, -⟩
  have h0 : inner' ≠ inner := fun h =>
    absurd (congrArg (fun x : HalfPlane => x.1 0) h) (by simp [inner, inner'])
  have h1 : inner' ≠ corner := fun h =>
    absurd (congrArg (fun x : HalfPlane => x.1 0) h) (by simp [corner, inner'])
  simp [marks, h0, h1] at h

/-- This marked half-plane has exactly one puncture. -/
theorem ncard_isPuncture_marks : {p | IsPuncture (𝓡∂ 2) marks p}.ncard = 1 := by
  have : {p | IsPuncture (𝓡∂ 2) marks p} = {inner} := by
    ext p
    simp only [mem_setOf_eq, mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => h ▸ isPuncture_inner⟩
    have hp : p = inner ∨ p = corner := by simpa [marks] using h.1
    rcases hp with rfl | rfl
    · rfl
    · exact absurd h not_isPuncture_corner
  rw [this, Set.ncard_singleton]

end HalfPlane

end MarkedSurface.PunctureSanity

end
