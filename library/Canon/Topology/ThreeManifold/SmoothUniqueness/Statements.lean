import Canon.Topology.Isotopy
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Uniqueness of smooth structures on 3-manifolds: statement

Munkres and Whitehead: a homeomorphism of smooth 3-manifolds without boundary is isotopic to a
diffeomorphism.  For two smooth structures on one space this says that they are isotopic: some
diffeomorphism that is isotopic to the identity carries one to the other.
-/

open scoped Manifold ContDiff

universe u v

namespace Manifold3

/-- Uniqueness of smooth structures in dimension three, up to isotopy: every homeomorphism `e`
between two smooth 3-manifolds without boundary, Hausdorff and second countable, is isotopic to a
diffeomorphism, by an isotopy through homeomorphisms.  In particular, homeomorphic smooth
3-manifolds are diffeomorphic.  The manifolds are modelled on `ℝ³`, so have no boundary; they need
be neither compact nor connected.  Taking `N` to be `M` with a second atlas and `e` the identity,
any two smooth structures on one topological 3-manifold are related by a diffeomorphism that is
isotopic to the identity.

Catalogue: qt-thm-w-uniqueness-of-smooth-structures-on-3-manifolds-m
First proved or stated (we believe): Munkres (1960), Obstructions to the smoothing of piecewise-differentiable homeomorphisms; Whitehead (1961), Manifolds with transverse fields in Euclidean space. -/
theorem munkresWhitehead_exists_isotopic_diffeomorph {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : Type v} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (e : M ≃ₜ N) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, e.IsotopicB f.toHomeomorph :=
  sorry

end Manifold3
