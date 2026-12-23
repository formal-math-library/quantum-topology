import Canon.QuantumTrace.SLn.TriangleMap
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Sanity

/-!
# A test of the values on the frame

The values of a triangle map on the quantum torus frame follow from those on the corner arcs, so an
algebra map with the latter values is a triangle map.
-/

namespace Skein.TriangleMapSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {n : ℕ} {F E' : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- A triangle map is a map with the values on the corner arcs of a smooth triangle, no two of whose
sides are glued. -/
theorem isSLnTriangleMap_iff {o : Manifold.Orientation I D} {w : Rˣ}
    {τ : Surface.IdealTriangulation D F E'} {f : F}
    {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n} :
    IsSLnTriangleMap w τ f φ ↔ τ.IsSmooth I o ∧ IsSLnTriangleMap.HasArcValues w τ f φ :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end Skein.TriangleMapSanity
