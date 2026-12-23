/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Statements
import Canon.PlaneCurve.OblomkovShende.Proofs.Clauses
import Canon.PlaneCurve.OblomkovShende.Proofs.SeriesIdentity
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.Main
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.Reading

/-!
# Proof of Maulik's theorem

## Main result

* `PlaneCurve.oblomkovShende_maulik_proved`
-/

open scoped Manifold
open Module AlgebraicTopology
open LaurentPolynomial (T)

namespace PlaneCurve

open SkeinStructure.PlaneCurve

/-- **Maulik's theorem (the Oblomkov–Shende identity)**, proved.

Route: the Milnor number, the link and the schemes of pairs are
`oblomkovShende_maulik_structural_clauses`; the series identity is
`unreducedSeries_eq_of_hasLinkLaw`, with the field of `exists_skeinReading`, the link law
`hasLinkLaw_of_squarefree` and `exponentSum_eq_milnorNumber`.  As in the published proof the law is
proved by induction through blow-ups, the Milnor number dropping by `milnorNumber_lt_of_factor`.
Departure: in place of framed stable pairs on the two sides of a flop, counted by the topological
vertex, a blow-up acts by the twist theorem `schurSeries_twistPoly` for lattices of a Weierstrass
polynomial, whose series is that of the germ by `germSeries_toSeries`; in place of coloured framed
invariants, a pattern is determined by its pairings with staircases of smooth branches
(`evalSeries_mul_staircase`, `forall_schur_of_forall_staircase`, `eq_zero_of_forall_schur`); in
place of cable formulas along Puiseux pairs, the link side uses the braid of the roots and the
satellite `ev_closure_satellite`; sign and monomial, for which he quotes the specialisation of
Oblomkov and Shende and formulas of Milnor, come from the crossings of that braid by
`exponentSum_eq_milnorNumber`.

Catalogue: qt-thm-w-oblomkovshende-conjecture-maulik-s-theorem-homfl -/
theorem oblomkovShende_maulik_proved (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f}) ∧
    (∃ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L ∧
      (∀ (k' : ℕ) (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'),
        IsSingularityLink f L' → k' = k.succ) ∧
      ∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ,
        IsSingularityLink f L' → L'.Equivalent L) ∧
    (∀ l m : ℕ,
      (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m (l + m),
        ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f (l + m) p.1.1 ∧
          (e p).1.2.toSubmodule = truncate f (l + m) p.1.2) ∧
      Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m (l + m)) ∧
      ∀ p ∈ nestedPairs f l m,
        (p.1, p.1) ∈ nestedPairs f l 0 ∧ (p.2, p.2) ∈ nestedPairs f (l + m) 0) ∧
    (∀ l : ℕ, {m : ℕ | eulerCharacteristic (nestedHilbertSpace f l m) ≠ 0}.Finite) ∧
    ∀ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L →
        Homfly.unreducedSeries L =
          HahnSeries.single (1 - (milnorNumber f : ℤ)) (T ((milnorNumber f : ℤ) - 1)) *
            nestedHilbertSeries f := by
  obtain ⟨h1, h2, h3, h4⟩ := oblomkovShende_maulik_structural_clauses f hf0 hf
  refine ⟨h1, h2, h3, h4, fun k L hL => ?_⟩
  obtain ⟨K, _, v, s, R, φ, hinj, hv, hs, hread⟩ := exists_skeinReading
  exact unreducedSeries_eq_of_hasLinkLaw R hinj hv hs (hread f) hf0 hf
    (hasLinkLaw_of_squarefree R hf0 hf) hL

end PlaneCurve
