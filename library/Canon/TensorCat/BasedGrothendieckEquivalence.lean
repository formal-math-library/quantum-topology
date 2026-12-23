import Canon.TensorCat.Grothendieck

/-!
# Grothendieck equivalence as an isomorphism of based rings

Two fusion categories are Grothendieck equivalent when their Grothendieck rings are isomorphic
as based rings: by a ring isomorphism that carries the basis of classes of simple objects of the
one bijectively onto that of the other.

* `TensorCat.IsBasedGrothendieckEquivalent C D`: such an isomorphism exists.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v₂ u₁ u₂

/-- Two monoidal categories with zero morphisms are Grothendieck equivalent, in the based form,
when there is a ring isomorphism between their Grothendieck rings that maps the set of classes
of simple objects of the first bijectively onto the set of classes of simple objects of the
second. For fusion categories these sets are the distinguished bases of the Grothendieck rings,
and the condition says that the two categories have the same fusion rules up to a bijection of
the labels.

See more: rowell-wang-math-tqc p.13
See more: rowell-wang-math-tqc p.13
Convention: the categories need not be fusion: the condition is stated for monoidal categories with zero morphisms, with the set of classes of simple objects in the place of the basis. -/
def IsBasedGrothendieckEquivalent (C : Type u₁) [Category.{v₁} C] [HasZeroMorphisms C]
    [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D] [HasZeroMorphisms D]
    [MonoidalCategory D] : Prop :=
  ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
    Set.BijOn e (GrothendieckRing.simpleClasses C) (GrothendieckRing.simpleClasses D)

end TensorCat
