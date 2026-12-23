import Canon.Lemmas.Port.Manifold.Surface.IsotopicDiffeomorph
import Canon.Port.SurfaceSmoothing.Statements

/-!
# Homeomorphisms of compact surfaces are isotopic to diffeomorphisms: proof
-/

open scoped Manifold ContDiff

namespace Port

/-- A homeomorphism of compact surfaces is isotopic to a diffeomorphism.

Route: `Port.exists_diffeomorph_isotopic_of_surface`, which smooths in one chart after another by
small motions (`Port.exists_small_motion_regular`) in place of triangulations or of the torus
trick. -/
theorem exists_diffeomorph_isotopicB_proved {S S' : Type*}
    [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S']
    (b : S ≃ₜ S') :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', Homeomorph.IsotopicB b Φ.toHomeomorph :=
  have : T2Space S := b.symm.t2Space
  exists_diffeomorph_isotopic_of_surface b

end Port
