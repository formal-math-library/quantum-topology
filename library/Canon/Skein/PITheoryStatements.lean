import Canon.Skein.RingTheory
import Canon.Skein.PITheory
import Canon.Skein.Representations

open scoped TensorProduct

namespace Canon.Skein

universe u

/-- [FKL unicity p. 7, prose; INPUT, cited from [31, Corollary 13.1.13]] If `R` is a finitely
generated module over its centre `Z(R)`, then `R` is a PI ring. -/
theorem isPIRing_of_finite_center {R : Type u} [Ring R] [Module.Finite (Subring.center R) R] :
    IsPIRing R := sorry

/-- [FKL unicity Theorem 2.3(a) (Posner's theorem); INPUT, cited from [4] or [31, Theorem
13.6.5]] Let `R` be a prime PI ring and `S = Z(R) \ {0}`. Then `S⁻¹R` is a central simple
algebra with centre `S⁻¹Z(R)`; this is taken as the definition of the PI degree of `R`, as the
PI degree of `S⁻¹R` (`fkl-unicity-def-pi-degree`, not separately asserted here).

(`S = Z(R) \ {0}` is `nonZeroDivisors (Subring.center R)`, which agrees with the nonzero elements
of `Z(R)` exactly when `Z(R)` is a domain; the hypothesis `[IsDomain (Subring.center R)]` stands
in for `R` prime, in the same way as on `Canon.Skein.rankOverCenter`, since that implication is a
separate theorem not reproved here. `S⁻¹Z(R)` is `FractionRing (Subring.center R)` and `S⁻¹R` is
`centralLocalization (nonZeroDivisors (Subring.center R))`; the `Ring`/`Algebra` instances on the
latter, recorded in the vocabulary only for the powers-of-one-element case
(`Canon.Skein.ringCentralLocalizationPowers`), are rebuilt locally here by the same unfolding
argument.) -/
theorem isCentralSimpleAlgebra_centralLocalization_of_isPrimeRing_of_isPIRing
    {R : Type u} [Ring R] [IsPrimeRing R] [IsDomain (Subring.center R)] (_hPI : IsPIRing R) :
    letI S := nonZeroDivisors (Subring.center R)
    letI : Ring (centralLocalization S) := by unfold centralLocalization; infer_instance
    letI : Algebra (FractionRing (Subring.center R)) (centralLocalization S) := by
      unfold centralLocalization; infer_instance
    IsCentralSimpleAlgebra (FractionRing (Subring.center R)) (centralLocalization S) := sorry

/-- [FKL unicity Theorem 2.3(b); INPUT, cited from [31, Lemma 17.7.2(i)]] Let `R` be a prime PI
ring and `I` a prime (two-sided) ideal of `R`. Then `R ⧸ I` is a prime PI ring, and the PI degree
of `R ⧸ I` is at most the PI degree of `R`.

(The PI degree comparison is stated through `IsPIDegree`, with no PI-degree function available in
the vocabulary for a general prime PI ring: for any `n` exhibiting the PI degree of `R` and any
`n'` exhibiting the PI degree of `R ⧸ I` via the central simple algebras of Theorem 2.3(a), `n' ≤
n`. The `[IsDomain (Subring.center R)]` and `[IsDomain (Subring.center I.ringCon.Quotient)]`
hypotheses stand in for `R`, resp. `R ⧸ I`, prime, as on the previous theorem; `R ⧸ I` is
`I.ringCon.Quotient`, matching `Canon.Skein.TwoSidedIdeal.IsPrime`'s own quotient.) -/
theorem isPrimeRing_and_isPIRing_and_isPIDegree_le_of_isPIDegree_of_twoSidedIdeal_isPrime
    {R : Type u} [Ring R] [IsPrimeRing R] [IsDomain (Subring.center R)] (_hPI : IsPIRing R)
    (I : TwoSidedIdeal R) (_hI : TwoSidedIdeal.IsPrime I)
    [IsDomain (Subring.center I.ringCon.Quotient)] :
    letI S := nonZeroDivisors (Subring.center R)
    letI SI := nonZeroDivisors (Subring.center I.ringCon.Quotient)
    letI : Ring (centralLocalization S) := by unfold centralLocalization; infer_instance
    letI : Algebra (FractionRing (Subring.center R)) (centralLocalization S) := by
      unfold centralLocalization; infer_instance
    letI : Ring (centralLocalization SI) := by unfold centralLocalization; infer_instance
    letI : Algebra (FractionRing (Subring.center I.ringCon.Quotient))
        (centralLocalization SI) := by unfold centralLocalization; infer_instance
    IsPrimeRing I.ringCon.Quotient ∧ IsPIRing I.ringCon.Quotient ∧
      ∀ n n' : ℕ,
        IsPIDegree (FractionRing (Subring.center R)) (centralLocalization S) n →
        IsPIDegree (FractionRing (Subring.center I.ringCon.Quotient))
          (centralLocalization SI) n' →
        n' ≤ n := sorry

end Canon.Skein
