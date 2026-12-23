import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Casson's theorem and the sign of the Casson invariant

A sixth of the coefficient of `q - 1` of the unified invariant, less that of the sphere, has
Casson's axioms; the invariant is single-valued by Kirby's theorem.
-/

noncomputable section

open scoped Manifold

namespace Canon

/-- **Casson's theorem.**

Route: the source quotes the theorem without proof; Casson builds the invariant from
representations in `SU(2)`. Departure: here it is a sixth of the coefficient of `q - 1` of
Habiro's unified invariant, less that of the sphere, which depends only on the manifold as the
values at roots of unity do (Kirby's theorem, `IsWRTInvariant.unique`,
`exists_unifiedWRTInvariant_of_singleValued`).
A knot in a homology sphere is presented with a framed link without linking
(`IsOrientedTube.exists_isPairPresentation`); switches of self-crossings and blow-downs reduce
the formula for surgery with coefficient `1` to the unknot
(`IsPairPresentation.satisfiesSurgeryFormula`), a switch moving both sides alike
(`IsPairPresentation.coeff_one_sub_switch`, `IsPairPresentation.secondDerivAtOne_sub_switch`).
Uniqueness: unit surgeries on knots join every homology sphere to the sphere
(`eq_sphere_of_surgery_invariant`). -/
theorem existsUnique_cassonInvariant_proved :
    (∀ (M : OrientedHomologySphere) (K : Set M.carrier) (τ : Circle × ℂ → M.carrier),
      IsSeifertFramedTube M.orientation K τ →
        IsReciprocalSurgery M.orientation M.orientation K 0 ∧
        ∀ m : ℤ, ∃ N : OrientedHomologySphere,
          IsReciprocalSurgery M.orientation N.orientation K m) ∧
    ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam :=
  existsUnique_cassonInvariant_of existsUnique_isCassonInvariant

/-- **The Casson invariant changes sign under reversal of orientation.**

Route: the standard argument from uniqueness: `M ↦ -lam M.reverse` has Casson's axioms, as
reversal turns surgery with coefficient `1 / n` into that with `-1 / n`
(`IsCassonInvariant.apply_reverse`). Departure: Casson's intersection count of representations is
not used. -/
theorem cassonInvariant_reverse_proved :
    (∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam) ∧
      ∀ lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam →
        ∀ M : OrientedHomologySphere, lam M.reverse = -lam M :=
  cassonInvariant_reverse_of existsUnique_isCassonInvariant

end Canon

end
