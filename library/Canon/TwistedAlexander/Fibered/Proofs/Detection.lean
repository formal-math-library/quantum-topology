/-
Proof of the theorem of Friedl and Vidussi that twisted Alexander polynomials detect fibred
3-manifolds.
-/
import Canon.Bridge.Proofs.TwistedAlexander.DetectionOfGeometrisation
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AlmostGeometricSupply
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ClosedTrichotomy
import Canon.Manifold3.Hyperbolisation.Proofs
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece
import Canon.Riemannian.SphericalSpaceForm.Proofs
import Canon.TwistedAlexander.Fibered.Statements

/-!
# Twisted Alexander polynomials detect fibred 3-manifolds: proof

The theorem is `TwistedAlexanderB.fibersOverCircle_of_geometrisation` at the proved hyperbolisation,
geometrisation and Poincaré theorems.  It has a file of its own, so that the converse, proved in
`Canon.TwistedAlexander.Fibered.Proofs`, does not import geometrisation.

* `TwistedAlexanderB.fibersOverCircle_of_isMonic_of_breadth_proved`.
-/

open scoped Manifold ContDiff

namespace TwistedAlexanderB

/-- **Twisted Alexander polynomials detect fibred 3-manifolds** (Friedl–Vidussi, Theorem 1.2):
proof.

Route: the class is reduced to an epimorphism
(`TwistedAlexanderB.fibersOverCircle_of_forall_surjective`). McMullen's connected norm minimising
surface with its splitting of the group is `TwistedAlexanderB.exists_norm_surface_splitting`; the
symmetry of the polynomials by duality is `TwistedAlexanderB.isMonic_invert_of_boundaryTori`;
Proposition 3.2, on the twisted homology of the two push-offs, is
`TwistedAlexanderB.Detection.IsSplitting.conditions`, and Proposition 1.7, on homomorphisms to
finite solvable groups, is `TwistedAlexanderB.bijective_comp_of_isSolvable`. Lemma 7.1 is
`TwistedAlexanderB.isIrreducible_or_homeomorph_circle_prod_sphere`, with the Poincaré conjecture
(`Riemannian.poincare_and_elliptisation_proved`) in
`TwistedAlexanderB.boundsBall_of_nullhomotopic_side`; Stallings's fibration theorem is
`TwistedAlexanderB.fibersOverCircle_of_fg_ker`. Departures: in place of Agol's theorem, the virtual
residual `p`-properties of the pieces (Theorem 1.9) and their gluing (Theorem 6.4) only residual
finiteness of the group is used (`TwistedAlexanderB.fg_ker_of_isMonic_and_breadth`), which follows
from hyperbolisation
(`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`) and
geometrisation (`Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_supply`) by
`Manifold3.residuallyFinite_of_geometrisation`; no reduction to closed manifolds (Lemma 7.2) or to
finite covers (Lemma 7.6) is made, and the theorem cited for classes of norm zero is not needed. -/
theorem fibersOverCircle_of_isMonic_of_breadth_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      Function.Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom φ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    Manifold3.FibersOverCircle φ :=
  fibersOverCircle_of_geometrisation
    (fun M _ _ _ _ _ _ _ =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
    (fun {_} _ _ _ _ _ _ _ hor hirr x hinf =>
      Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_supply
        (fun _ _ _ _ _ _ _ _ _ horM hirrM y hinfM =>
          Geometrisation.exists_almostGeometric_supply horM hirrM y hinfM)
        Manifold3.seifert_or_finiteVolume_of_isAtoroidal hor hirr x hinf)
    (fun M _ _ _ _ _ _ => Riemannian.poincare_and_elliptisation_proved M)
    o hbd x₀ φ hφ h

end TwistedAlexanderB
