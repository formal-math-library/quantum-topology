import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Composite
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Invariance
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.PulledModel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Biequivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.LocalEquivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Equivalence

/-!
# From the presentation to the classification by stellar Frobenius algebras

Homomorphisms out of a symmetric monoidal bicategory with a presentation are those out of the
presented one, and the latter are classified by stellar Frobenius algebras for the unoriented
presentation. So a presentation of unoriented bordisms classifies unoriented theories by stellar
Frobenius algebras.

## Main results

* `SymmetricMonoidalPresentation.Free.biequivalent_homomorphism`: an equivalence out of a presented
  bicategory gives one between bicategories of homomorphisms.
* `StellarFrobenius.isBiequivalence_theoryPseudofunctor`: the algebraic half of the classification.
* `StellarFrobenius.biequivalent_of_presentation`: the classification, given a presentation.
-/

universe t v w t' v' w' u

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalPresentation.Free

/-- An equivalence out of a presented symmetric monoidal bicategory gives an equivalence between
the bicategories of homomorphisms into any symmetric monoidal bicategory. -/
theorem SymmetricMonoidalPresentation.Free.biequivalent_homomorphism
    {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M] (C : Type t') [Bicategory.{w', v'} C]
    [SymmetricMonoidalBicategory C] {φ : SymmetricMonoidalHomomorphism P.Free M}
    (hφ : φ.IsEquivalence) :
    Biequivalent (SymmetricMonoidalHomomorphism M C) (SymmetricMonoidalHomomorphism P.Free C) := by
  obtain ⟨I, hI⟩ := exists_model_areEquivalentObjects φ
  exact ⟨_, isBiequivalence_restrictionPseudofunctor C
    (hφ.of_areEquivalentObjects hI : IsBiequivalence (evalPseudofunctor I))⟩

namespace StellarFrobenius

variable {k : Type u} [CommRing k]

/-- The pseudofunctor to theories is an equivalence of bicategories. -/
theorem isBiequivalence_theoryPseudofunctor : IsBiequivalence (theoryPseudofunctor k) :=
  ⟨Bord2.Unoriented.exists_stellarFrobenius_areEquivalentObjects,
    theoryPseudofunctor_isEquivalence_mapFunctor⟩

/-- Theories out of a bicategory with the unoriented presentation are classified by stellar
Frobenius algebras. -/
theorem biequivalent_of_presentation {M : Type t} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M]
    {φ : SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free M}
    (hφ : φ.IsEquivalence) :
    Biequivalent (SymmetricMonoidalHomomorphism M (Alg2 k)) (StellarFrobenius k) := by
  obtain ⟨F, hF⟩ := biequivalent_homomorphism (Alg2 k) hφ
  obtain ⟨G, hG⟩ : Biequivalent
      (SymmetricMonoidalHomomorphism Bord2.Unoriented.presentation.Free (Alg2 k))
      (StellarFrobenius k) :=
    Biequivalent.symm ⟨_, isBiequivalence_theoryPseudofunctor⟩
  exact ⟨_, hF.comp hG⟩

end StellarFrobenius

end Canon
