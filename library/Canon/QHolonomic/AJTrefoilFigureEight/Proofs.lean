import Canon.QHolonomic.AJTrefoilFigureEight.Statements
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.APolynomial.FigureEight
import Canon.Lemmas.APolynomial.TrefoilKnots
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.QHolonomic.AJModel
import Canon.Lemmas.QHolonomic.FigureEightJones
import Canon.Lemmas.QHolonomic.MirrorRecurrence

/-!
# The AJ conjecture for the trefoil and the figure-eight knot: proof

The statement is proved through three models (`QHolonomic.aj_of_isClosure`): for each of the three
knots a braid word closing to it, a recurrence polynomial of the function of the word, and a
knot isotopic to it with a peripheral pair whose A-polynomial is known.

* The right-handed trefoil is the closure of `σ₀³`; the function of this word is the sequence
  `QHolonomic.trefoilSeq` with the recurrence polynomial `QHolonomic.trefoilPoly`, and the knot
  is isotopic to the torus knot `T(2, 3)`, whose A-polynomial is `(L - 1) (L M⁶ + 1)`.
* The left-handed trefoil is the mirror image: its function is the image of that of the
  right-handed trefoil under `t ↦ t⁻¹`, and the knot is isotopic to the torus knot `T(2, -3)`
  with the A-polynomial `(L - 1) (L + M⁶)`.
* The figure-eight knot is the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`; the function of this word is Habiro's
  sum `QHolonomic.figureEightSeq`, with a recurrence polynomial of degree three in `L`, and the
  group of the closed braid with its peripheral pair is given by the Artin presentation, for which
  the A-polynomial is `(L - 1) (M⁴ L² - (M⁸ - M⁶ - 2 M⁴ - M² + 1) L + M⁴)`.
-/

open scoped Manifold

namespace QHolonomic

/- With the imports of this file Lean finds other instances than the statement file does for
`IsDomain ℂ`, for unique sums in `ℤ` and for the faithful action of `ℂ[t, t⁻¹]` on itself. The
instances of the statement file get priority, so that the theorem below has the type of the
statement term for term. -/
attribute [local instance 2000] instIsDomain TwoUniqueSums.of_covariant_left
  Module.Free.instFaithfulSMulOfNontrivial Module.Free.self

open LaurentPolynomial in
/-- Garoufalidis, Proposition 1.5: the trefoil knots and the figure-eight knot have the AJ
property, and their characteristic and deformation varieties are essentially equal.

Route: the proof follows Section 3 of the source, with its computer calculations replaced by
proofs.  The formulas (4) and (5) of Habiro and Lê for the coloured Jones functions, which the
source quotes, are derived from the state sums of the braid words `σ₀³` and `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`
(`ColoredJones.wordFunction_rightTrefoil`, `ColoredJones.normalized_figureEight_eq_sum` with
`ColoredJones.wordFunction_eq_figureEightSeq`), the left-handed trefoil being the mirror image
(`QHolonomic.exists_isRecurrencePolynomial_leftTrefoil`).  The A-polynomials (6) and (7), which
the source quotes from Cooper, Culler, Gillet, Long and Shalen, are
`APolynomial.exists_isPeripheralPair_isAPolynomial_rightTrefoil`,
`APolynomial.exists_isPeripheralPair_isAPolynomial_leftTrefoil` and
`APolynomial.isAPolynomial_figureEight_artin`, the last for the peripheral pair of the closed
braid in the Artin presentation (`Braid.IsClosedBraid.exists_isPeripheralPair_figureEight`).
The recursion relations, which the source finds with the program qZeil, are
`QHolonomic.isRecurrencePolynomial_trefoilSeq` and `QHolonomic.figureEightSeq_recurrence`.
Departure: that the recursions have minimal order, which the source takes from the program qHyper
and from its Lemma 3.1, is proved from the growth of the degrees of the coloured Jones polynomials
(`QHolonomic.isRecurrencePolynomial_trefoilSeq`, `QHolonomic.figureEightSeq_not_rational`) and, for
the figure-eight knot, from the discriminant of the quadratic factor at `t = -1` not being a square
(`QHolonomic.exists_isRecurrencePolynomial_figureEight` through
`QHolonomic.exists_isRecurrencePolynomial_of_inhomogeneous`).  Departure: the recursions are found
with coefficients normalised over `ℂ[t, t⁻¹]`; that the recurrence polynomial can be chosen with
integer coefficients, which the source takes from the integrality of the coloured Jones function,
is `QHolonomic.exists_isIntegralRecurrencePolynomial_wordFunction`, and such a polynomial is a unit
multiple of the one found (`QHolonomic.IsIntegralRecurrencePolynomial.map_laurent`,
`QHolonomic.IsRecurrencePolynomial.exists_unit_mul_laurent`).  Departure: the step from the two
polynomials to the two varieties, for which the source's Lemma 2.3 gives no details, and the
independence of the choices, which it does not discuss, are carried out: the characteristic variety
is computed from a recurrence polynomial
(`QHolonomic.exists_purePart_characteristicVariety_recurrenceIdeal`, on the values of the whole
ideal by `QHolonomic.characteristicVariety_eq`), its curves are those of its closure
(`MvPolynomial.purePart_zeroLocus_vanishingIdeal`), the coloured Jones function of the knot is the
function of the braid word by Markov's theorem (`ColoredJones.IsJonesFunction.eq_wordFunction`),
and the peripheral pairs of isotopic knots correspond
(`Knot.Link.IsotopicB.exists_mulEquiv_of_isPeripheralPair`); the assembly is
`QHolonomic.aj_of_isClosure`. -/
theorem aj_trefoil_figureEight_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h₀ : K.IsotopicB Knot.figureEight.toSphere ∨ K.IsotopicB Knot.leftTrefoil.toSphere ∨
      K.IsotopicB Knot.rightTrefoil.toSphere)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∀ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α →
        ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
          IsMEssentiallyEqual
            (α.map (Polynomial.mapRingHom (eval₂ (Int.castRingHom ℂ) (-1))))
            (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
      IsEssentiallyEqual
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
          (characteristicVariety (eval₂ (RingHom.id ℂ) (-1)) t (by simp [ht])
            (recurrenceIdeal t J))))
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (Knot.deformationVariety K))) := by
  rcases h₀ with hK | hK | hK
  · -- the figure-eight knot
    have hcl : Braid.IsClosure (Braid.BraidGroup.mk 3
        (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
      rw [Braid.ClosedBraid.mk_figureEightWord]
      exact Braid.ClosedBraid.isClosure_figureEight
    have haeval : (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
        Polynomial.C Polynomial.X]
        ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 ^ 4 * MvPolynomial.X 0 ^ 2 -
          (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 1 ^ 6 - 2 * MvPolynomial.X 1 ^ 4 -
            MvPolynomial.X 1 ^ 2 + 1) * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ)) =
        (Polynomial.X - 1) * (Polynomial.C (Polynomial.X ^ 4) * Polynomial.X ^ 2 -
          Polynomial.C (Polynomial.X ^ 8 - Polynomial.X ^ 6 - 2 * Polynomial.X ^ 4 -
            Polynomial.X ^ 2 + 1) * Polynomial.X + Polynomial.C (Polynomial.X ^ 4)) := by
      simp [map_ofNat]
    obtain ⟨w₂, L₂, hw₂, hL₂, hiso₂⟩ := hcl
    obtain ⟨L, hL, hiso⟩ := hL₂.exists_isotopic_of_mk_eq hw₂
    obtain ⟨x', μ', ℓ', Θ, hp', hμ, hℓ⟩ :=
      Braid.IsClosedBraid.exists_isPeripheralPair_figureEight hL
    refine aj_of_isClosure K t ht hK ⟨w₂, L₂, hw₂, hL₂, hiso₂⟩ _ ?_ ?_ ?_
      (hK.trans (Knot.Link.IsotopicB.toSphere
        ((Knot.Link.IsotopicB.symm hiso₂).trans hiso))) hp'
      ((IsAPolynomial.mulEquiv_iff Θ).mp
        (APolynomial.isAPolynomial_figureEight_artin _ _ hμ hℓ))
    · rw [haeval]
      exact exists_isRecurrencePolynomial_figureEight t ht
    · rw [haeval]
      exact figureEightPoly_isPrimitive_and_coeff_zero_ne_zero.1
    · rw [haeval]
      exact figureEightPoly_isPrimitive_and_coeff_zero_ne_zero.2
  · -- the left-handed trefoil
    have hcl : Braid.IsClosure (Braid.BraidGroup.mk 2
        (FreeGroup.mk [(0, false), (0, false), (0, false)])) Knot.leftTrefoil := by
      have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
          FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
      rw [h1, map_pow, map_inv, Braid.BraidGroup.mk_of]
      exact Braid.ClosedBraid.isClosure_leftTrefoil
    have haeval : (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
        Polynomial.C Polynomial.X]
        ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 6) :
          MvPolynomial (Fin 2) ℤ)) =
        (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (Polynomial.X ^ 6)) := by
      simp
    obtain ⟨x', μ', ℓ', hp', hA'⟩ := APolynomial.exists_isPeripheralPair_isAPolynomial_leftTrefoil
    refine aj_of_isClosure K t ht hK hcl _ ?_ ?_ ?_
      (hK.trans ((Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
        (Knot.torusKnot_isotopic_swap (-3) 2 _ _))) hp' hA'
    · rw [haeval]
      exact exists_isRecurrencePolynomial_leftTrefoil t ht
    · rw [haeval]
      exact leftTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero.1
    · rw [haeval]
      exact leftTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero.2
  · -- the right-handed trefoil
    have hcl : Braid.IsClosure (Braid.BraidGroup.mk 2
        (FreeGroup.mk [(0, true), (0, true), (0, true)])) Knot.rightTrefoil := by
      have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
          FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
      rw [h1, map_pow, Braid.BraidGroup.mk_of]
      exact Braid.ClosedBraid.isClosure_rightTrefoil
    have haeval : (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
        Polynomial.C Polynomial.X]
        ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1) :
          MvPolynomial (Fin 2) ℤ)) =
        (Polynomial.X - 1) * (Polynomial.C (Polynomial.X ^ 6) * Polynomial.X + 1) := by
      simp [mul_comm]
    obtain ⟨x', μ', ℓ', hp', hA'⟩ := APolynomial.exists_isPeripheralPair_isAPolynomial_rightTrefoil
    refine aj_of_isClosure K t ht hK hcl _ ?_ ?_ ?_
      (hK.trans ((Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
        (Knot.torusKnot_isotopic_swap 3 2 _ _))) hp' hA'
    · rw [haeval, ColoredJones.wordFunction_rightTrefoil t ht]
      exact ⟨trefoilPoly t, isRecurrencePolynomial_trefoilSeq t ht,
        isMEssentiallyEqual_map_trefoilPoly_neg_one t ht⟩
    · rw [haeval]
      exact rightTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero.1
    · rw [haeval]
      exact rightTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero.2

end QHolonomic
