/-
The Reshetikhin–Turaev evaluation of sliced diagrams of coloured tangles.
-/
import Canon.ModifiedTrace
import Canon.Published3.Tangle.EndsObject
import Canon.Published3.Tangle.SlicedTangle

/-!
# The evaluation of sliced diagrams in a ribbon category

The strands of a sliced diagram are coloured by objects of a ribbon category and its coupons by
morphisms.  The diagram then has a value, a morphism from the object of its lower row of ends to the
object of its upper row: a crossing gives the braiding or its inverse, a turning point gives one of
the four duality morphisms, a coupon gives its colour, and diagrams side by side, or on top of each
other, give the tensor product, or the composite, of their values.

The braided category and the automorphism `θ` of its identity functor, in use the twist of a ribbon
category, are those of `RibbonDiagramB.eval`, which evaluates diagrams written as expressions.

## Main definitions

* `Published3.ElementaryTangle.evaluation`: the values of the elementary tangles.
* `Published3.SlicedTangle.evaluation`: the value of a sliced diagram.
-/

universe u v w w'

namespace Published3

open CategoryTheory MonoidalCategory Diagram.Layered

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The object of two rows side by side is the tensor product of their objects, by associators and
a unitor. -/
def endsObjectAppend (F : I → C) :
    (s t : List (TangleEnd I)) → (endsObject F (s ++ t) ≅ endsObject F s ⊗ endsObject F t)
  | [], t => (λ_ (endsObject F t)).symm
  | a :: s, t => whiskerLeftIso (a.toObject F) (endsObjectAppend F s t) ≪≫
      (α_ (a.toObject F) (endsObject F s) (endsObject F t)).symm

/-- The object of a row of two ends is the tensor product of their objects, by a unitor. -/
def endsObjectPair (F : I → C) (a b : TangleEnd I) :
    endsObject F [a, b] ≅ a.toObject F ⊗ b.toObject F :=
  whiskerLeftIso (a.toObject F) (ρ_ (b.toObject F))

/-- The tensor product of the identity of the row `p`, a morphism between the objects of two rows
and the identity of the row `q`. -/
def endsWhisker (F : I → C) (p q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    (f : endsObject F s ⟶ endsObject F t) :
    endsObject F (p ++ s ++ q) ⟶ endsObject F (p ++ t ++ q) :=
  (endsObjectAppend F (p ++ s) q).hom ≫
    ((endsObjectAppend F p s).hom ≫ endsObject F p ◁ f ≫ (endsObjectAppend F p t).inv) ▷
      endsObject F q ≫ (endsObjectAppend F (p ++ t) q).inv

variable [BraidedCategory C] {bot top : K → List (TangleEnd I)}

/-- The value of an elementary tangle, when the strands of colour `i` stand for the object `F i` and
the coupon `k` for the morphism `G k`:

* a coupon gives its morphism;
* a cap gives the evaluation `V^* ⊗ V ⟶ 𝟙` if its right end runs upwards, and the evaluation on the
  other side, `V ⊗ V^* ⟶ 𝟙`, if its right end runs downwards;
* a cup gives the coevaluation `𝟙 ⟶ V ⊗ V^*` if its left end runs upwards, and the coevaluation on
  the other side, `𝟙 ⟶ V^* ⊗ V`, if its left end runs downwards;
* a crossing gives the braiding of the objects of its lower ends if the strand from the lower left
  to the upper right is over, and the inverse of the braiding of the objects of its upper ends if
  it is under.

See more: bbc-spin-modular-categories p.12
Convention: defined for any automorphism `θ` of the identity functor of a braided category with duals; it is the twist of a ribbon category in the source. -/
def ElementaryTangle.evaluation (θ : 𝟭 C ≅ 𝟭 C) (F : I → C)
    (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)) :
    (g : ElementaryTangle I K) → (endsObject F (g.bottom bot) ⟶ endsObject F (g.top top))
  | .inl k => G k
  | .inr (.inl (i, true)) => (endsObjectPair F (i, false) (i, true)).hom ≫ ε_ (F i) (F i)ᘁ
  | .inr (.inl (i, false)) =>
      (endsObjectPair F (i, true) (i, false)).hom ≫ ModifiedTrace.twistedEvaluation θ (F i)
  | .inr (.inr (.inl (i, true))) => η_ (F i) (F i)ᘁ ≫ (endsObjectPair F (i, true) (i, false)).inv
  | .inr (.inr (.inl (i, false))) =>
      ModifiedTrace.twistedCoevaluation θ (F i) ≫ (endsObjectPair F (i, false) (i, true)).inv
  | .inr (.inr (.inr (a, b, true))) =>
      (endsObjectPair F a b).hom ≫ (β_ (a.toObject F) (b.toObject F)).hom ≫
        (endsObjectPair F b a).inv
  | .inr (.inr (.inr (a, b, false))) =>
      (endsObjectPair F a b).hom ≫ (β_ (b.toObject F) (a.toObject F)).inv ≫
        (endsObjectPair F b a).inv

/-- The value of a word of simple tangles that leads from `s` to `t`: the composite of the values of
the simple tangles, each of which is the value of its elementary tangle tensored with the identities
of the vertical strands on both sides. -/
def wordEvaluation (θ : 𝟭 C ≅ 𝟭 C) (F : I → C)
    (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)) {t : List (TangleEnd I)} :
    (w : List (SimpleTangle I K)) → {s : List (TangleEnd I)} →
      IsPath TangleEnd.flip bot top s w t → (endsObject F s ⟶ endsObject F t)
  | [], _, h => eqToHom (congrArg (endsObject F) h)
  | l :: w, _, h => eqToHom (congrArg (endsObject F) h.1) ≫
      endsWhisker F l.1 l.2.2 (ElementaryTangle.evaluation θ F G l.2.1) ≫
        wordEvaluation θ F G w h.2

/-- The value of a sliced diagram, when the strands of colour `i` stand for the object `F i` and the
coupon `k` for the morphism `G k`: the Reshetikhin–Turaev functor on diagrams, from the object of
the lower row of ends to the object of the upper row.

See more: bbc-spin-modular-categories p.12
See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: defined for any automorphism `θ` of the identity functor of a braided category with duals; it is the twist of a ribbon category in the sources. -/
def SlicedTangle.evaluation (θ : 𝟭 C ≅ 𝟭 C) (F : I → C)
    (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)) {s t : List (TangleEnd I)}
    (T : SlicedTangle bot top s t) : endsObject F s ⟶ endsObject F t :=
  wordEvaluation θ F G T.1 T.2

end Published3
