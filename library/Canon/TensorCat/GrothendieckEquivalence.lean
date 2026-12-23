/-
Grothendieck equivalence of monoidal categories.
-/
import Canon.TensorCat.Grothendieck

/-!
# Grothendieck equivalence

Two fusion categories with the same fusion rules need not be equivalent as monoidal
categories; the weaker relation of having isomorphic Grothendieck rings, by an isomorphism
that matches the classes of simple objects, is called Grothendieck equivalence. Low-rank
classifications of modular categories are stated up to this relation.

* `TensorCat.IsGrothendieckEquivalent C D`: the Grothendieck rings of `C` and `D` are
  isomorphic as based rings.

The definition only needs the Grothendieck ring, so it is stated for monoidal categories with
zero morphisms; its intended use is for fusion categories, where the classes of simple
objects form a basis of the Grothendieck ring.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v₂ u₁ u₂

/-- Two monoidal categories with zero morphisms are Grothendieck equivalent when there is a
ring isomorphism between their Grothendieck rings that maps the set of classes of simple
objects of the first onto the set of classes of simple objects of the second.

Convention: the isomorphism of Grothendieck rings is one of based rings: it maps the set of classes of simple objects onto the set of classes of simple objects; for fusion categories these classes are the distinguished bases, and the two categories then have the same fusion rules up to relabelling.

See more: rowell-wang-math-tqc p.13 -/
def IsGrothendieckEquivalent (C : Type u₁) [Category.{v₁} C] [HasZeroMorphisms C]
    [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D] [HasZeroMorphisms D]
    [MonoidalCategory D] : Prop :=
  ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
    e '' GrothendieckRing.simpleClasses C = GrothendieckRing.simpleClasses D

end TensorCat
