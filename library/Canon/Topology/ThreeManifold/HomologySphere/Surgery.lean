import Canon.Topology.ThreeManifold.Surgery
import Canon.AlgebraicTopology.SingularHomology.Chains

open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

/-- An integral homology sphere: a smooth closed connected oriented 3-manifold in which every
singular 1-cycle with integer coefficients is a boundary.

See more: habiro-unified-wrt p.60
See more: meilhan-borromean-casson p.2
See more: habiro-unified-wrt p.1
Convention: only H₁ = 0 is asked; for closed connected oriented 3-manifolds this gives the homology of the 3-sphere, by duality and universal coefficients. One manifold is recorded; its class up to orientation-preserving homeomorphism is an element of `HomologySphere.HomeoClass`. -/
structure IntegralHomologySphere where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [connectedSpace : ConnectedSpace carrier]
  orientation : ManifoldOrientation (𝓡 3) carrier
  /-- Every singular 1-cycle bounds. -/
  h₁ : LinearMap.ker ((TopCat.of carrier).singularBoundary 0) ≤
    LinearMap.range ((TopCat.of carrier).singularBoundary 1)

attribute [instance] IntegralHomologySphere.topologicalSpace IntegralHomologySphere.chartedSpace
  IntegralHomologySphere.isManifold IntegralHomologySphere.compactSpace
  IntegralHomologySphere.t2Space IntegralHomologySphere.connectedSpace

instance IntegralHomologySphere.secondCountableTopology (X : IntegralHomologySphere) :
    SecondCountableTopology X.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier

namespace IntegralHomologySphere

instance : CoeSort IntegralHomologySphere Type := ⟨carrier⟩

end IntegralHomologySphere

namespace FramedLink

def IsAdmissible (L : FramedLink (ℝ × ℝ × ℝ)) : Prop :=
  ∃ Λ, L.IsLinkingMatrix Λ ∧ (∀ j k, j ≠ k → Λ j k = 0) ∧ ∀ k, Λ k k = 1 ∨ Λ k k = -1

end FramedLink
