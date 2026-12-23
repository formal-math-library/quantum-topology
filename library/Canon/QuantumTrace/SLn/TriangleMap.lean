/-
The quantum trace of the ideal triangle on the quantum torus frame.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Frame

/-!
# The triangle map on the quantum torus frame

The values of an algebra map on the corner arcs of an ideal triangle give its values on Lê and Yu's
quantum torus frame, so a triangle map is constructed from its values on the arcs.

## Main results

* `Skein.IsSLnTriangleMap.HasArcValues.hasFrameValues`: the values on the frame.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {n : ℕ} {F E' : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- The values on the quantum torus frame follow from those on the corner arcs. -/
theorem IsSLnTriangleMap.HasArcValues.hasFrameValues {o : Manifold.Orientation I D} {w : Rˣ}
    {τ : Surface.IdealTriangulation D F E'} {f : F}
    {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (h : HasArcValues w τ f φ) : HasFrameValues w τ f φ := by
  intro a v C C' K hC hC' hK i j k hi hj hk hn
  rw [Units.smul_def, map_smul φ, map_mul φ, QuantumGroup.map_qdet φ, QuantumGroup.map_qdet φ]
  simp only [(h.2 _ _ _ _).1 (hC _ _), (h.2 _ _ _ _).2 (hC' _ _)]
  rw [FurtherTheory.TriangleFrame.qdet_mul_qdet w h.1 f a v hK hi hj hk hn, smul_smul,
    Units.inv_mul, one_smul]

/-- A smooth triangulation meets the first condition on a triangle map. -/
instance IsSLnTriangleMap.coeIsSmooth {o : Manifold.Orientation I D} {w : Rˣ}
    {τ : Surface.IdealTriangulation D F E'} {f : F}
    {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n} :
    Coe (τ.IsSmooth I o) (τ.IsSmooth I o ∧ (HasArcValues w τ f φ → HasFrameValues w τ f φ)) :=
  ⟨fun h => ⟨h, HasArcValues.hasFrameValues⟩⟩

end Skein
