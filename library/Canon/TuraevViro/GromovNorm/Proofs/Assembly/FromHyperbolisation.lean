/-
The growth bound from the hyperbolisation of atoroidal pieces alone.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AlmostGeometricSupply
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ClosedTrichotomy
import Canon.Riemannian.SphericalSpaceForm.Proofs
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.FromGeometrisation

/-!
# The growth bound from hyperbolisation

Of the three facts of geometrisation behind the decomposition, elliptisation is proved and the
trichotomy of closed manifolds follows from the flow with surgery and the hyperbolisation of
atoroidal pieces, so the latter is the only input of the growth bound.

## Main results

* `TuraevViro.Assembly.exists_upperGrowthRate_le_mul_simplicialVolume_of_hyperbolisation`.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Manifold ContDiff EReal

namespace TuraevViro.Assembly

/-- **The growth bound from the hyperbolisation of atoroidal pieces.** -/
theorem exists_upperGrowthRate_le_mul_simplicialVolume_of_hyperbolisation
    (hpiece : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanHalfSpace 3) M] (k : ℕ) (_ : Manifold3.BoundaryTori M k)
        (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
        (T : GluedTetrahedra M),
        T.upperGrowthRate ≤ ((C * TopManifold.simplicialVolume μ : ℝ) : EReal) :=
  exists_upperGrowthRate_le_mul_simplicialVolume_of_decomposition
    (decompositionExists_of_geometrisation hpiece
      (Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_supply
        (fun _ _ _ _ _ _ _ _ _ h₁ h₂ y h₃ =>
          Geometrisation.exists_almostGeometric_supply h₁ h₂ y h₃) hpiece)
      fun N _ _ _ _ _ _ hN x hx =>
        (Riemannian.poincare_and_elliptisation_proved N hN x hx).1)

end TuraevViro.Assembly

end
