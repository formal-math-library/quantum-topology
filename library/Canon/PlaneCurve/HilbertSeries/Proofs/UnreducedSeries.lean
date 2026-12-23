/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.IdempotentModel
import Canon.PlaneCurve.HilbertSeries.Statements
import Canon.PlaneCurve.OblomkovShende.Proofs
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.Weighted

/-!
# Proof of the conjecture of Oblomkov and Shende on the HOMFLY polynomial of an algebraic link

## Main results

* `PlaneCurve.hilbertSeries_eq_nestedHilbertSeries`
* `PlaneCurve.unreducedSeries_eq_hilbertSeries_proved`
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace PlaneCurve

/-- The series of the integrals of `(1 - a²) ^ m` over the punctual Hilbert schemes of a germ is
the series of its nested punctual Hilbert schemes. -/
theorem hilbertSeries_eq_nestedHilbertSeries (f : convergentSeries) :
    hilbertSeries f = nestedHilbertSeries f :=
  hilbertSeries_eq_nestedHilbertSeries_of_piece f fun _ _ _ B _ hlN =>
    (SkeinStructure.Constructible.eulerCharacteristic_generatorPiece B hlN).2

/-- **The Oblomkov–Shende conjecture**, proved.

Route: the link and the formula with the nested Hilbert schemes are
`PlaneCurve.oblomkovShende_maulik_proved`, Maulik's theorem, by induction through blow-ups as in his
paper.  The integral form follows by `PlaneCurve.hilbertSeries_eq_nestedHilbertSeries_of_piece`: the
nested scheme over an ideal with `r` generators is the Grassmannian of its quotient by the maximal
ideal times it, of Euler characteristic `r.choose m`, and the binomial theorem sums these to
`(1 - a²) ^ r`.  Departures: a blow-up acts by the twist theorem for lattices of a Weierstrass
polynomial (`SkeinStructure.PlaneCurve.schurSeries_twistPoly`), in place of framed stable pairs on
the two sides of a flop, and patterns are compared on staircases of smooth branches
(`SkeinStructure.PlaneCurve.forall_schur_of_forall_staircase`), in place of coloured framed
invariants.  So the theorem of Diaconescu, Hua and Soibelman on framed stable pairs and the flop
formulas of Toda and Calabrese are not used, nor is the topological vertex for nodal curves: the
induction on the Milnor number (`SkeinStructure.PlaneCurve.hasLinkLaw_of_squarefree`) ends at smooth
branches (`SkeinStructure.PlaneCurve.hasPattern_linearProduct`). In place of Puiseux pairs and of
the skein formulas of Morton and others for cables and torus links, the link is the closure of the
braid of the roots, to which a blow-up adds one full twist
(`SkeinStructure.PlaneCurve.hasPattern_twist`);
`SkeinStructure.PlaneCurve.exponentSum_eq_milnorNumber` fixes the monomial, where the paper compares
with Oblomkov and Shende.  The paper states and proves the integral form itself and has no nested
schemes.  Here the Euler characteristic is additive because on each stratum it equals the compactly
supported one (`SkeinStructure.Constructible.eulerCharacteristic_generatorPiece`): a complex affine
algebraic set is a finite cover of one coordinate fewer, whose spheres of large radius have Euler
characteristic zero by induction on the dimension.

Catalogue: qt-thm-w-oblomkovshende-conjecture-homfly-pt-polynomial-o -/
theorem unreducedSeries_eq_hilbertSeries_proved (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink f L) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L →
        Homfly.unreducedSeries L = HahnSeries.single (1 - (milnorNumber f : ℤ))
            (T ((milnorNumber f : ℤ) - 1)) * hilbertSeries f ∧
        Homfly.unreducedSeries L = HahnSeries.single (1 - (milnorNumber f : ℤ))
            (T ((milnorNumber f : ℤ) - 1)) * nestedHilbertSeries f := by
  obtain ⟨-, ⟨k, L₀, hL₀, -⟩, -, -, hser⟩ := oblomkovShende_maulik_proved f hf0 hf
  refine ⟨⟨k, L₀, hL₀⟩, fun n L hL => ⟨?_, hser n L hL⟩⟩
  rw [hilbertSeries_eq_nestedHilbertSeries]
  exact hser n L hL

end PlaneCurve
