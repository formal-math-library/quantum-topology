/-
The decomposition and the growth bound, from the geometrisation of the pieces.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.FromInputs
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.ClosedPieces
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Decomposition
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.FiniteGroup
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Main
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Components
import Canon.TuraevViro.GromovNorm.Proofs.Gluing.CutTorus
import Canon.TuraevViro.GromovNorm.Proofs.Hyperbolic.Growth
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Main
import Canon.TuraevViro.GromovNorm.Proofs.Spheres.Sphere
import Canon.TuraevViro.GromovNorm.Proofs.Spheres.Sum

/-!
# The growth bound from geometrisation

The decomposition of an irreducible manifold bounded by tori needs three facts of geometrisation:
hyperbolisation of atoroidal pieces, the trichotomy of closed manifolds with infinite fundamental
group, and elliptisation of those with finite fundamental group, which makes them Seifert
fibred. The growth bound follows from the decomposition, the bounds for the pieces being proved.

## Main results

* `TuraevViro.Assembly.decompositionExists_of_geometrisation`: the decomposition.
* `TuraevViro.Assembly.exists_upperGrowthRate_le_mul_simplicialVolume_of_decomposition`: the
  bound.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Manifold ContDiff EReal

namespace TuraevViro.Assembly

/-- **The decomposition from geometrisation.** -/
theorem decompositionExists_of_geometrisation
    (hpiece : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → Manifold3.IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (Manifold3.SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          Manifold3.IsPi1Injective (range fun p => c (p, 0)))
    (hell : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.IsOrientableB (𝓡 3) N → ∀ x : N, Finite (FundamentalGroup N x) →
        Riemannian.IsSphericalSpaceForm 3 N) :
    DecompositionExists :=
  decompositionExists_of_inputs
    (fun N _ _ _ _ _ _ _ hN hirr hbd =>
      NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_inputs hgeo N hN hirr hbd)
    hpiece
    (fun N _ h hconn hb hirr ha =>
      seifert_or_hyperbolic_of_closed hgeo
        (fun N' _ _ _ _ _ _ _ hN x hx =>
          nonempty_seifertFibration_of_finite_of_elliptisation hell N' hN x hx)
        N h hconn hb hirr ha)

/-- **The growth bound from the decomposition**, which geometrisation supplies. -/
theorem exists_upperGrowthRate_le_mul_simplicialVolume_of_decomposition
    (hdec : DecompositionExists) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanHalfSpace 3) M] (k : ℕ) (_ : Manifold3.BoundaryTori M k)
        (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
        (T : GluedTetrahedra M),
        T.upperGrowthRate ≤ ((C * TopManifold.simplicialVolume μ : ℝ) : EReal) :=
  let ⟨_, hhyp⟩ := exists_hyperbolicBound
  exists_upperGrowthRate_le_mul_simplicialVolume_of_inputs cutTorusBound componentsBound sumBound
    sphereBound seifertBound hhyp hdec

end TuraevViro.Assembly

end
