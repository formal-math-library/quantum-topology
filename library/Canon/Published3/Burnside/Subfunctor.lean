/-
Parts of a functor to the Burnside category.
-/
import Canon.Lemmas.Burnside.Elements
import Canon.Lemmas.Burnside.Restrict
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Subfunctors and quotients of a functor to the Burnside category

Let `F` be a strictly unitary lax 2-functor from a category to the Burnside category, and choose a
subset `P c` of the finite set `F c` for every object `c`. If no element of `F` leads from `P` out
of `P`, the elements of `P` form a subfunctor of `F` and the other elements a quotient of `F`. Both
are restrictions of `F`: the correspondence of a morphism keeps the elements with source and target
in the subsets.

## Main definitions

* `Published3.IsDownwardClosed P`: the objects with the property `P` form a downward closed
  subcategory of a category.
* `Published3.BurnsideFunctor.IsIntervalClosed F P`: with the two ends of a pair of composable
  elements, the subsets contain the middle; they are convex.
* `Published3.BurnsideFunctor.restriction F P hP`: the functor on the elements of `P`.
-/

universe v₁ u₁ u

open CategoryTheory Burnside

namespace Published3

/-- The full subcategory of the objects with the property `P` is **downward closed** if it contains,
with an object `x`, all objects `y` for which there are morphisms from `x` to `y`. For a flow
category these are the objects `y` for which the moduli space `M(x, y)` is not empty, and `x`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.27
Convention: stated for any category, where the source has a flow category. -/
def IsDownwardClosed {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty C) : Prop :=
  ∀ ⦃x y : C⦄, Nonempty (x ⟶ y) → P x → P y

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier}

namespace BurnsideFunctor

variable (F P)

/-- The elements of the subsets `P c` of the finite sets `F c`, as objects of the category of
elements of the functor `F` to the Burnside category. -/
def elementsIn : ObjectProperty (Elements F) := fun x => x.2 ∈ P x.1

/-- The subsets `P c` of the finite sets `F c` of a functor `F` to the Burnside category are
**interval closed**, or convex: if an element of `F f` has its source in `P`, and an element of
`F g` that starts where the first one ends has its target in `P`, then the point between them lies
in `P`.

See more: standard notion (a convex, or interval closed, part of a category) -/
def IsIntervalClosed : Prop :=
  ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z) (a : (F.map f.toLoc).carrier)
    (b : (F.map g.toLoc).carrier), (F.map f.toLoc).target a = (F.map g.toLoc).source b →
    (F.map f.toLoc).source a ∈ P x → (F.map g.toLoc).target b ∈ P z →
    (F.map f.toLoc).target a ∈ P y

variable {F P}

/-- The elements of the subsets are downward closed if every element of a correspondence `F f` whose
source lies in `P` has its target in `P`. -/
theorem isDownwardClosed_elementsIn_iff : IsDownwardClosed (elementsIn F P) ↔
    ∀ ⦃x y : C⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ P x → (F.map f.toLoc).target a ∈ P y :=
  ⟨fun h x y f a => h (x := ⟨x, _⟩) (y := ⟨y, _⟩) ⟨⟨f, a, rfl, rfl⟩⟩,
    fun h _ _ ⟨⟨f, a, hx, hy⟩⟩ hP => (hy ▸ h f a (hx.symm ▸ hP) :)⟩

end BurnsideFunctor

open BurnsideFunctor

/-- Downward closed subsets are interval closed. -/
theorem IsDownwardClosed.isIntervalClosed (hP : IsDownwardClosed (elementsIn F P)) :
    IsIntervalClosed F P :=
  fun _ _ _ f _ a _ _ ha _ => isDownwardClosed_elementsIn_iff.1 hP f a ha

/-- The complements of downward closed subsets are interval closed. -/
theorem IsDownwardClosed.isIntervalClosed_compl (hP : IsDownwardClosed (elementsIn F P)) :
    IsIntervalClosed F fun c => (P c)ᶜ :=
  fun _ _ _ _ g _ b hab _ hb ha =>
    hb (isDownwardClosed_elementsIn_iff.1 hP g b (hab ▸ ha))

variable (F P) in
/-- **The restriction of a functor `F` to the Burnside category** to interval closed subsets
`P c ⊆ F c`: the functor with the set `P c` at `c`, whose correspondence at a morphism `f` consists
of the elements of `F f` with source and target in `P`. It is a subfunctor of `F` if `P` is downward
closed, and a quotient of `F` if the complement of `P` is.

See more: lawson-lipshitz-sarkar-burnside p.68
Convention: for any functor and any interval closed subsets; the source takes the Khovanov functor on the cube and the generators that label the circle through the base point in one chosen way. -/
def BurnsideFunctor.restriction (hP : IsIntervalClosed F P) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u} :=
  restrict F P hP

end Published3
