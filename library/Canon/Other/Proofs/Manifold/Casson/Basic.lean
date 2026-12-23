import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.Casson.SecondDerivative
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.OrientedHomeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Casson's axioms for an invariant of integral homology spheres

An oriented integral homology sphere is a closed oriented smooth 3-manifold with the homology of
the 3-sphere. Casson's invariant is an integer-valued function of these, unchanged by
orientation-preserving homeomorphisms, zero on the 3-sphere and changing under surgery with
coefficient `1 / n` on a knot by `n / 2` times the second derivative of its Alexander polynomial.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- An oriented integral homology 3-sphere: a closed oriented smooth 3-manifold which is an
integral homology sphere.

-/
structure OrientedHomologySphere extends ClosedOrientedManifold 3 where
  /-- It has the homology of the 3-sphere. -/
  isIntegralHomologySphere : IsIntegralHomologySphere carrier

namespace OrientedHomologySphere

/-- The same homology sphere with the opposite orientation.
-/
@[reducible]
def reverse (M : OrientedHomologySphere) : OrientedHomologySphere :=
  ⟨M.toClosedOrientedManifold.reverse, M.isIntegralHomologySphere⟩

end OrientedHomologySphere

/-- `d` is the change of Casson's invariant under surgery with coefficient `1 / n` on a knot with
normalised Alexander polynomial `Δ`: half of `n Δ'' (1)`, which is an integer. -/
def IsSurgeryChange (n : ℤ) (Δ : ℤ[T;T⁻¹]) (d : ℤ) : Prop :=
  2 * d = n * secondDerivAtOne Δ

/-- Casson's axioms for an integer-valued function `lam` of oriented integral homology spheres:
for a knot with normalised Alexander polynomial `Δ` twice the change of `lam` under surgery with
coefficient `1 / n` is `n Δ'' (1)`, it is `0` on the 3-sphere, and it takes equal values on two
homology spheres related by an orientation-preserving homeomorphism.

-/
structure IsCassonInvariant (lam : OrientedHomologySphere → ℤ) : Prop where
  surgery : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (n : ℤ) (Δ : ℤ[T;T⁻¹]),
    IsReciprocalSurgery M.orientation N.orientation K n →
    IsNormalizedAlexanderPolynomialIn M.carrier K Δ →
    IsSurgeryChange n Δ (lam N - lam M)
  sphere : ∀ M : OrientedHomologySphere,
    Nonempty (M.carrier ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ SphereThree) → lam M = 0
  invariant : ∀ (M N : OrientedHomologySphere) (f : M.carrier ≃ₜ N.carrier),
    IsTopologicallyOrientationPreserving M.orientation N.orientation f → lam M = lam N

end Canon
