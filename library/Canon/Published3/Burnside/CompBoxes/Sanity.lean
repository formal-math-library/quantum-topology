/-
Tests for the composite of two collections of little boxes.
-/
import Canon.Published3.Burnside.CompBoxes

/-!
# Tests for the composite of two collections of little boxes

* The corners of the box of a pair are those of the box of the second element, moved into the box of
  the first.
* The box map of the composite is the composite of the box maps.
-/

namespace Published3.BurnsideFunctor.Sanity

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {k : ℕ}
  {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (e₂ : Config k (F.map g.toLoc).source)
  (e₁ : Config k (F.map f.toLoc).source)

/-- The lower corner of the box of a pair. -/
theorem compBoxes_lower (b : (F.map g.toLoc).carrier) (a : (F.map f.toLoc).carrier)
    (h : (F.map f.toLoc).target a = (F.map g.toLoc).source b) (j : Fin k) :
    (compBoxes F f g e₂ e₁).lower ((F.mapComp f.toLoc g.toLoc).toEquiv ⟨(b, a), h⟩) j =
      e₁.lower a j + (e₁.upper a j - e₁.lower a j) * e₂.lower b j :=
  congrFun (relabel_lower _ _ _) j

/-- The upper corner of the box of a pair. -/
theorem compBoxes_upper (b : (F.map g.toLoc).carrier) (a : (F.map f.toLoc).carrier)
    (h : (F.map f.toLoc).target a = (F.map g.toLoc).source b) (j : Fin k) :
    (compBoxes F f g e₂ e₁).upper ((F.mapComp f.toLoc g.toLoc).toEquiv ⟨(b, a), h⟩) j =
      e₁.lower a j + (e₁.upper a j - e₁.lower a j) * e₂.upper b j :=
  congrFun (relabel_upper _ _ _) j

/-- The box map of the composite is the composite of the box maps. -/
theorem induced_compBoxes (w : Wedge (F.obj ⟨x⟩).carrier k) :
    induced (F.map (f ≫ g).toLoc).source (F.map (f ≫ g).toLoc).target (compBoxes F f g e₂ e₁) w =
      induced (F.map g.toLoc).source (F.map g.toLoc).target e₂
        (induced (F.map f.toLoc).source (F.map f.toLoc).target e₁ w) :=
  (induced_relabel _ _ w).trans (induced_boxComp e₂ e₁ w)

end Published3.BurnsideFunctor.Sanity
