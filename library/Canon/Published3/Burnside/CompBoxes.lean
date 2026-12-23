/-
The composite of two collections of little boxes along a Burnside functor.
-/
import Canon.Lemmas.Burnside.Boxes
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The composite of two collections of little boxes

A spatial refinement of a functor `F` to the Burnside category refines the correspondences of `F` by
maps between wedges of spheres that are given by collections of little boxes. The composite of two
such maps is given by the boxes of the second collection, placed inside those of the first.

## Main definition

* `Published3.BurnsideFunctor.compBoxes F f g e₂ e₁`: the collection for `f ≫ g`.
-/

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap

namespace Published3.BurnsideFunctor

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {k : ℕ}

/-- The **composite** `e₂ ∘ e₁` of a collection `e₁` of little boxes labelled by `F f` and a
collection `e₂` labelled by `F g`, for morphisms `f : x ⟶ y` and `g : y ⟶ z`: the inverse images of
the boxes of `e₂` under the box map of `e₁`, labelled by `F g ×_{F y} F f ≅ F (g ∘ f)`. The box of a
pair `(b, a)` is the box of `b`, shrunk into the box of `a` by the map that stretches the box of `a`
to the unit box.

See more: lawson-lipshitz-sarkar-burnside p.45 -/
def compBoxes {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (e₂ : Config k (F.map g.toLoc).source)
    (e₁ : Config k (F.map f.toLoc).source) : Config k (F.map (f ≫ g).toLoc).source :=
  relabel (F.mapComp f.toLoc g.toLoc) (boxComp e₂ e₁)

end Published3.BurnsideFunctor
