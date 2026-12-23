/-
Tests of the equivalence of central algebras.
-/
import Canon.BraidedDualizability.BrTensDuality.Sanity
import Canon.Published3.BraidedMorita.CentralEquivalence

/-!
# Tests of the equivalence of central algebras

It is an invertible centered bimodule category; it is reflexive and symmetric. The zero algebra is
not equivalent to the identity of the vector spaces, and the central structure matters.
-/

namespace Published3.CentralEquivalenceSanity

open CategoryTheory PrTensor BraidedDualizability BraidedDualizability.FamilyDual

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- Two central algebras are equivalent exactly when a centered bimodule category between them has
an inverse. -/
theorem areEquivalentCentral_iff (C D : CentralAlg A B) :
    AreEquivalentCentral C D ↔ ∃ (M : CenteredBimod C D) (N : CenteredBimod D C)
      (P : CenteredBimod C C) (Q : CenteredBimod D D),
      Nonempty (CenteredBimod.Composite M N P) ∧
        Nonempty (Bicategory.Equivalence P (CenteredBimod.regular C)) ∧
          Nonempty (CenteredBimod.Composite N M Q) ∧
            Nonempty (Bicategory.Equivalence Q (CenteredBimod.regular D)) :=
  isEquivalentOne_top_iff (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩) ⟨C, trivial⟩ ⟨D, trivial⟩

/-- Every central algebra is equivalent to itself. -/
theorem refl (C : CentralAlg A B) : AreEquivalentCentral C C :=
  isEquivalentOne_refl _

/-- Equivalence of central algebras is symmetric. -/
theorem symm {C D : CentralAlg A B} (h : AreEquivalentCentral C D) : AreEquivalentCentral D C :=
  isEquivalentOne_symm h

/-- The zero algebra over the vector spaces is not equivalent to the identity 1-morphism. -/
theorem not_zero : ¬ AreEquivalentCentral (CentralAlg.zero (BrTensCat.vect k) (BrTensCat.vect k))
    (CentralAlg.regular (BrTensCat.vect k)) :=
  (not_isEquivalentOne_zero_regular trivial).1

/-- The vector spaces are in two ways a central algebra over the pairs of vector spaces, through the
first and through the second space of a pair; these two are not equivalent. -/
theorem not_points : ¬ AreEquivalentCentral
    (famAlgRight (k := k) fun _ : PUnit.{u + 1} => ULift.up.{u} true)
    (famAlgRight (k := k) fun _ : PUnit.{u + 1} => ULift.up.{u} false) :=
  not_isEquivalentOne_points k

end Published3.CentralEquivalenceSanity
