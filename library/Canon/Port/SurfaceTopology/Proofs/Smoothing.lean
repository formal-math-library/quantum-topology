/-
Proofs of the ported smoothing results for surfaces.
-/
import Canon.Port.SurfaceTopology.Statements
import Canon.Lemmas.Surface.ClosedSmoothStructure
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Port.Manifold.Surface.SmoothDiscParam

/-!
# Smoothing discs and surfaces: proofs

## Main results

* `SurfaceTopology.exists_smooth_disc_proved`, `SurfaceTopology.exists_chartedSpace_isManifold_proved`
-/

open Set Metric Function
open scoped Manifold ContDiff

-- instance resolution as in the statements, whose imports are fewer
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing

namespace SurfaceTopology

/-- Smooth reparametrisation of a disc.

Route: `Port.exists_smooth_disc`, which smooths the charts pulled back to the disc square by
square; `Manifold.exists_partialDiffeomorph_of_injOn` gives the diffeomorphism onto the image. -/
theorem exists_smooth_disc_proved {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {G : ℂ → M}
    (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (ball 0 1))
    (hint : MapsTo G (ball 0 1) (I.interior M)) :
    ∃ G' : ℂ → M, ContinuousOn G' (closedBall 0 1) ∧ EqOn G' G (sphere 0 1) ∧
      InjOn G' (ball 0 1) ∧ G' '' ball 0 1 = G '' ball 0 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ G' z) ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞,
        Φ.source = ball 0 1 ∧ Φ.target = G '' ball 0 1 ∧ EqOn Φ G' (ball 0 1) := by
  obtain ⟨G', hc, heq, hi', him, hloc⟩ := Port.exists_smooth_disc hG hi hint
  obtain ⟨Φ, hs, ht, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn hloc hi' isOpen_ball
  exact ⟨G', hc, heq, hi', him, hloc, Φ, hs, ht.trans him, fun z _ => congrFun hΦ z⟩

/-- Closed topological surfaces admit smooth structures.

Route: `Surface.exists_chartedSpace_isManifold_of_isClosedManifold`; no triangulation is used,
unlike Radó and Moise: charts are smoothed one at a time by conformal maps of Jordan domains. -/
theorem exists_chartedSpace_isManifold_proved {X : Type*} [TopologicalSpace X]
    (h : TopManifold.IsClosedManifold 2 X) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs :=
  Surface.exists_chartedSpace_isManifold_of_isClosedManifold h

end SurfaceTopology
