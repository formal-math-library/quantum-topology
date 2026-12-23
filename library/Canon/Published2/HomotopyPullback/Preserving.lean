import Canon.HigherCat.HomotopyPullback

/-!
# Functors that preserve homotopy pullback squares

For functors between categories of diagrams of spaces, such as n-uple simplicial spaces.
-/

universe u v₁ v₂ w₁ w₂

open CategoryTheory HigherCat

namespace Published2

variable {J : Type w₁} {K : Type w₂} [Category.{v₁} J] [Category.{v₂} K]

/-- A functor `F` from diagrams of spaces of shape `J` to diagrams of spaces of shape `K` preserves
homotopy pullback squares when it takes every square of diagrams of Kan complexes that is a homotopy
pullback square at every object of `J` to a square that is one at every object of `K`.

See more: standard textbooks
Convention: spaces are simplicial sets, and the squares are tested on diagrams of Kan complexes; the values of `F` may be any diagrams. -/
def PreservesHomotopyPullbacks (F : (J ⥤ SSet.{u}) ⥤ K ⥤ SSet.{u}) : Prop :=
  ∀ ⦃W X Y Z : J ⥤ SSet.{u}⦄ (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
    (∀ j, SSet.KanComplex (W.obj j)) → (∀ j, SSet.KanComplex (X.obj j)) →
      (∀ j, SSet.KanComplex (Y.obj j)) → (∀ j, SSet.KanComplex (Z.obj j)) →
        (∀ j, IsHomotopyPullback (a.app j) (b.app j) (f.app j) (g.app j)) →
          ∀ k, IsHomotopyPullback ((F.map a).app k) ((F.map b).app k) ((F.map f).app k)
            ((F.map g).app k)

end Published2
