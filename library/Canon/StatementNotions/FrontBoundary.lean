/-
The front boundary functor from 2-handlebodies to relative cobordisms.
-/
import Canon.StatementNotions.PresentedCobordism
import Canon.StatementNotions.RelativeCobordismCat

/-!
# The front boundary functor

A 4-dimensional relative 2-handlebody is sent to its front boundary, the cobordism that its Kirby
tangles present.

## Main definitions

* `StatementNotions.IsFrontBoundary.Of f x`: the relative cobordism `x` is the front boundary of the
  2-handlebody `f`.
* `StatementNotions.IsFrontBoundary B`: the functor `B` sends 2-handlebodies to front boundaries.
-/

open CategoryTheory Kirby

noncomputable section

namespace StatementNotions

/-- The relative cobordism `x` is the front boundary of the 2-handlebody `f`: every Kirby tangle of
`f` presents it. -/
def IsFrontBoundary.Of {X Y : HandlebodyCat} (f : X ⟶ Y)
    (x : RelativeCobordismCat.of X.genus ⟶ RelativeCobordismCat.of Y.genus) : Prop :=
  ∀ D ∈ HandlebodyCat.representatives f, PresentsCobordism D x

/-- The functor `B` from 4-dimensional relative 2-handlebodies to 3-dimensional relative cobordisms
is the **front boundary**: it keeps the genera, and every diagram of a 2-handlebody `f` presents the
cobordism `B.map f`.

See more: bbrp-algebraic-presentation-4 p.43
See more: bbrp-algebraic-presentation-4 p.44
Convention: 2-handlebodies are given by their Kirby tangles, as in `Kirby.HandlebodyCat`; since a diagram presents one class only, there is at most one such functor. The source does not describe the braiding of relative cobordisms for which the functor is braided: it is the crossing of two identity cobordisms. -/
def IsFrontBoundary (B : HandlebodyCat ⥤ RelativeCobordismCat) : Prop :=
  ∃ h : ∀ X : HandlebodyCat, B.obj X = RelativeCobordismCat.of X.genus,
    ∀ (X Y : HandlebodyCat) (f : X ⟶ Y),
      IsFrontBoundary.Of f (eqToHom (h X).symm ≫ B.map f ≫ eqToHom (h Y))

end StatementNotions

end
