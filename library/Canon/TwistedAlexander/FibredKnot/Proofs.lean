/-
Proof of the criterion of Friedl and Vidussi for fibred knots.
-/
import Canon.Bridge.Proofs.TwistedAlexander.KnotDetectionOfHyperbolisation
import Canon.Manifold3.Hyperbolisation.Proofs
import Canon.TwistedAlexander.FibredKnot.Statements

/-!
# Twisted Alexander polynomials detect fibred knots: proof

Knot groups are residually finite by hyperbolisation, so the criterion for knots with residually
finite group holds for every knot.
-/

open scoped Manifold

namespace TwistedAlexanderB

/-- **Friedl–Vidussi criterion for fibred knots**: proof.

Route: the source quotes the forward direction from Friedl and Kim (Theorem 1.1), here
`TwistedAlexanderB.isMonic_and_breadth_of_isFibred_knot`. Conversely the knot group splits along a
least genus Seifert surface (`TwistedAlexanderB.exists_isSplitting_of_isMonic`, in place of
McMullen's norm minimising surface); the polynomials are symmetric
(`TwistedAlexanderB.associated_invert_of_knot`); the two push-offs are isomorphisms on the twisted
homology of degrees 0 and 1, Proposition 3.2 (`TwistedAlexanderB.Detection.IsSplitting.conditions`),
and so give bijections on homomorphisms to finite solvable groups, Proposition 1.7
(`TwistedAlexanderB.bijective_comp_of_isSolvable`); Stallings's fibration theorem is
`TwistedAlexanderB.isFibred_of_fg_ker`. Departures: in place of Agol's theorem, the virtual residual
`p`-properties of the pieces and the gluing of Theorem 6.4 only residual finiteness of the knot
group is used (`TwistedAlexanderB.Detection.IsSplitting.fg_ker_of_conditions`), which follows from
hyperbolisation of manifolds bounded by tori
(`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`) by
`Manifold3.residuallyFinite_knotExterior`; no reduction to closed manifolds is made. -/
theorem isFibred_iff_isMonic_and_breadth_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) :
    Knot.IsFibred K ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
        Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ) :=
  isFibred_iff_isMonic_and_breadth_of_hyperbolisation
    (fun M _ _ _ _ _ _ _ =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
    K T x₀ φ hφ

end TwistedAlexanderB
