import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomEssential
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.TheoryPseudofunctor

/-!
# The pseudofunctor to theories is locally an equivalence

Every transformation between the theories of two stellar separable symmetric Frobenius algebras is
isomorphic to that of a morphism, and 2-morphisms correspond bijectively to modifications, so the
pseudofunctor is an equivalence on each category of 1-morphisms.
-/

universe u

namespace Canon.StellarFrobenius

open CategoryTheory Bicategory Bord2 SymmetricMonoidalPresentation.Free

/-- The pseudofunctor to theories is an equivalence on each category of 1-morphisms. -/
theorem theoryPseudofunctor_isEquivalence_mapFunctor {k : Type u} [CommRing k]
    (X Y : StellarFrobenius k) : ((theoryPseudofunctor k).mapFunctor X Y).IsEquivalence :=
  have h := theoryPseudofunctor_mapFunctor_full_faithful X Y
  { faithful := h.2
    full := h.1
    essSurj := ⟨fun θ => by
      obtain ⟨f, ⟨i⟩⟩ := Hom.exists_transformation_iso θ
      exact ⟨f, ⟨i⟩⟩⟩ }

end Canon.StellarFrobenius
