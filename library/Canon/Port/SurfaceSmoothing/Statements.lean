import Canon.Topology.Isotopy
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Homeomorphisms of compact surfaces are isotopic to diffeomorphisms
-/

open scoped Manifold ContDiff

namespace Port

/-- A homeomorphism `b` from a compact smooth surface without boundary to a Hausdorff one is
isotopic to a diffeomorphism: it is joined to one by a homotopy through homeomorphisms.

Catalogue: qt-thm-w-port-exists-diffeomorph-areisotopic -/
theorem exists_diffeomorph_isotopicB {S S' : Type*}
    [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S']
    (b : S ≃ₜ S') :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', Homeomorph.IsotopicB b Φ.toHomeomorph :=
  sorry

end Port
