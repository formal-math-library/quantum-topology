import Canon.Other.Proofs.StableHomotopy.StableRestriction
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory
import Canon.Other.Proofs.StableHomotopy.SymmetryType.TimeReversal
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableRestrictionBijective

/-!
# Proofs: stable theories are the reflection positive ones, the torsion ones the discrete ones
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- The comparison map from stable theories to reflection positive ones is a bijection.

Route: Freed–Hopkins obtain Remark 8.39 from Theorem 8.20, that the square (8.43) is a homotopy
pullback, by decreasing induction over the stages (Propositions 8.46 and 8.49) with a transfer
(Lemma 8.52). Departure: their Corollary 7.33, `bijOn_restriction_isTypeP_of_isAndersonDual`, takes
the place of the induction, and an equator of the sphere that of the transfer: it shows that a
reflection positive theory has Type P, `isTypeP_toBulk`. Spaces of maps are replaced by classes of
maps of spans, so what remains of the pullback is that a class on the twist of `MTH` is determined
by its underlying class and its restriction, `eq_of_forget_of_restrict`, and a theory by its two
projections, `eq_of_toBulk_eq_of_toPositive_eq`; their Lemma 8.48 is the vanishing used in both.
A model of `IZ(1)` is `exists_isAndersonDual`, the splitting `nonempty_splitting`. -/
theorem bijective_stableRestriction_proved (P : StableSymmetryType) (n : ℕ) (hn : 0 < n)
    (h₁ : n = 1 → P.HasTimeReversal) :
    (∃ J : Spectrum, IsAndersonDual J) ∧
    Nonempty (P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn)) ∧
    ∀ J : Spectrum, IsAndersonDual J →
    ∀ σ : P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn),
      Function.Bijective (σ.stableRestriction hn (J := J)) :=
  ⟨exists_isAndersonDual, P.nonempty_splitting _ _ _,
    fun _ hJ σ => σ.bijective_stableRestriction_of_isAndersonDual hn h₁ hJ⟩

/-- The comparison map is a bijection and carries the torsion classes onto the deformation classes
of discrete theories.

Route: Freed–Hopkins deduce Theorem 1.1 from (8.22) and Proposition 8.26: discrete classes are the
kernel of composition with the inclusion into `HR(1)`, and by Lemma 7.39, which is rational, this
composition is injective on `[MTH, Σ^(n+1) IZ(1)] ⊗ R`. The bijection is
`bijective_stableRestriction_proved` and the discrete classes are that kernel,
`exists_borelFibre_lift_iff`; a torsion class is in it as positive multiples are invertible on the
real target, `forgetPositivity_stableRestriction_comp_eq_trivial`. Departure: the converse does not
use rational homology. A class in the kernel is zero on `π_(n+1) MTH`, so it is a character of
`π_n MTH` with values in the nonzero complex numbers, and this group is finitely generated up to
an exponent, `fgUpToExponent_stableBordismSpectrum`, so that a multiple of the character has a
logarithm, `isTorsionClass_of_inducedMap_eq_zero`. This finiteness rests on the stems of positive
degree having exponents, `exists_nsmul_stem_eq_zero`, and on stages of Milnor's join. -/
theorem image_stableRestriction_isTorsionClass_proved (P : StableSymmetryType) (n : ℕ) (hn : 0 < n)
    (h₁ : n = 1 → P.HasTimeReversal) :
    (∃ J : Spectrum, IsAndersonDual J) ∧
    Nonempty (P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn)) ∧
    ∀ J : Spectrum, IsAndersonDual J →
    (∃ (H : BorelSpectrum TwoGroup)
      (i : gammaTwist (Action.trivial TwoGroup (J.shift (n + 1))) ⟶ H),
      IsRealExponentialInclusion i) ∧
    ∀ σ : P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn),
      Function.Bijective (σ.stableRestriction hn (J := J)) ∧
        ∀ (H : BorelSpectrum TwoGroup)
          (i : gammaTwist (Action.trivial TwoGroup (J.shift (n + 1))) ⟶ H),
          IsRealExponentialInclusion i →
            σ.stableRestriction hn '' {u | IsTorsionClass u} =
              deformationClassesOfDiscreteTheories i :=
  ⟨exists_isAndersonDual, P.nonempty_splitting _ _ _, fun _ hJ =>
    ⟨hJ.exists_isRealExponentialInclusion n, fun σ =>
      ⟨σ.bijective_stableRestriction_of_isAndersonDual hn h₁ hJ, fun _ i hi =>
        σ.image_isTorsionClass_eq_discrete hn h₁ hJ i hi⟩⟩⟩

end StableHomotopy

end Canon

end
