import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Classification
import Canon.Other.Proofs.TQFT.Extended.Presentation.Proofs.Unoriented
import Canon.Other.Proofs.Algebra.MoritaBicategory.Naturality
import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.TQFT.Extended.StellarFrobenius
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Proof of the classification of unoriented theories by stellar Frobenius algebras
-/

namespace Canon

universe u

/-- Theorem 3.54 of Schommer-Pries's thesis.

Route: the thesis's proof. Theorem 0.4 replaces the bordism bicategory by the presented one
(`unorientedBordism_presentation_proved`, `biequivalent_homomorphism`). In place of Theorem 2.78
and Proposition 2.74, homomorphisms, transformations and modifications out of the presented
bicategory are described by their values at the generators (`exists_model_areEquivalentObjects`,
`exists_evalComponents_iso`, `existsUnique_evalModification`). The algebraic half is
`StellarFrobenius.isBiequivalence_theoryPseudofunctor`: a stellar Frobenius algebra gives a model,
a morphism a transformation and a 2-morphism a modification, and up to equivalence each arises
once; Morita theory enters through the internal equivalences of the bicategory of algebras. -/
theorem unorientedExtendedTQFT_stellarFrobenius_proved (k : Type u) [CommRing k] :
    Biequivalent (SymmetricMonoidalHomomorphism (BordismPoints PUnit.{1}) (Alg2 k))
      (StellarFrobenius k) := by
  obtain ⟨φ, hφ⟩ := unorientedBordism_presentation_proved
  exact StellarFrobenius.biequivalent_of_presentation hφ

end Canon
