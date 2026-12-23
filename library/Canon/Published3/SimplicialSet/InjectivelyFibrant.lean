/-
Injectively fibrant diagrams of simplicial sets.
-/
import Canon.HigherCat.WeakEquivalence

/-!
# Injectively fibrant diagrams

The diagrams of simplicial sets on a category have a model structure whose weak equivalences and
cofibrations are those of the single simplicial sets. Its fibrant objects have limits that are
homotopy limits.

## Main definition

* `Published3.IsInjectivelyFibrant Z`: a diagram is a fibrant object of this model structure.
-/

open CategoryTheory

namespace Published3

universe u

/-- A diagram `Z` of simplicial sets is **injectively fibrant** when every map from a diagram `A` to
`Z` extends along every monomorphism `i : A ⟶ B` of diagrams whose components are weak homotopy
equivalences.

See more: lurie-htt p.848
Convention: the source's model category is that of simplicial sets with the Kan-Quillen model structure, whose cofibrations are the monomorphisms. -/
def IsInjectivelyFibrant {J : Type*} [Category* J] (Z : J ⥤ SSet.{u}) : Prop :=
  ∀ ⦃A B : J ⥤ SSet.{u}⦄ (i : A ⟶ B) [Mono i], (∀ j, HigherCat.IsWeakEquivalence (i.app j)) →
    ∀ f : A ⟶ Z, ∃ g : B ⟶ Z, i ≫ g = f

end Published3
