/-
Homeomorphic closed smooth 3-manifolds are diffeomorphic: statements.
-/
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smoothing homeomorphisms of 3-manifolds

In dimension three the topological type of a closed orientable smooth manifold determines its
smooth type, with or without orientations.
-/

open scoped Manifold ContDiff

namespace Canon.Port

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- Closed connected orientable smooth 3-manifolds `M` and `M'` that are homeomorphic are
diffeomorphic.

Catalogue: qt-thm-w-port-nonempty-diffeomorph-of-homeomorph -/
theorem nonempty_diffeomorph_of_homeomorph (hM : Manifold.IsOrientableB (𝓡 3) M)
    (hM' : Manifold.IsOrientableB (𝓡 3) M') (h : Nonempty (M ≃ₜ M')) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') :=
  sorry

/-- Let `o` and `o'` orient the closed connected smooth 3-manifolds `M` and `M'`.  If a
homeomorphism from `M` to `M'` preserves orientation in the sense of local degree, then a
diffeomorphism from `M` to `M'` preserves the orientations.

Catalogue: qt-thm-w-port-exists-diffeomorph-of-homeomorph -/
theorem exists_diffeomorph_of_homeomorph (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M')
    (h : ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' D :=
  sorry

end Canon.Port
