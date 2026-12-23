import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Surgery presentations of oriented three-manifolds

A framed link in `ℝ³ ⊆ S³` presents the oriented manifold obtained by surgery with its framing
numbers. Presented manifolds are compared by orientation-preserving homeomorphisms, and the
linking matrix gives the two counts that normalise surgery invariants.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Two oriented three-manifolds are orientation-preservingly homeomorphic: some homeomorphism
between them preserves orientation.
-/
def AreOrientedHomeomorphic (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) N) : Prop :=
  ∃ h : M ≃ₜ N, IsTopologicallyOrientationPreserving o o' h

namespace SpatialFramedLink

/-- The framed link is a surgery presentation of the oriented manifold: some framed link isotopic
to it gives the manifold by integral surgery, each component with its framing number.

-/
def IsSurgeryPresentation (L : SpatialFramedLink) (o : ManifoldOrientation (𝓡 3) M) : Prop :=
  ∃ L' : SpatialFramedLink,
    L.IsIsotopicUnoriented L' ∧ L'.toLink.IsIntegralSurgery L'.framingNumber o

/-- The number `σ₊` of positive eigenvalues of the linking matrix, counted with multiplicity.

-/
def sigmaPos (L : SpatialFramedLink) : ℕ :=
  sigPos (IntegralForm.realForm L.linkingMatrix)

/-- The number `σ₋` of negative eigenvalues of the linking matrix, counted with multiplicity.

-/
def sigmaNeg (L : SpatialFramedLink) : ℕ :=
  sigNeg (IntegralForm.realForm L.linkingMatrix)

end SpatialFramedLink

end Canon
