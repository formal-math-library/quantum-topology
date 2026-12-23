/-
Natural isomorphisms of functors to the Burnside category.
-/
import Canon.Burnside.Bicategory
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Natural isomorphisms of Burnside functors

Two strictly unitary lax 2-functors from a category to the Burnside category are naturally
isomorphic if bijections of their sets and of their correspondences match all of their structure.

## Main definition

* `Published3.BurnsideFunctor.NaturalIso F G`: the natural isomorphisms from `F` to `G`.
-/

universe v₁ u₁ u

open CategoryTheory Burnside

namespace Published3.BurnsideFunctor

variable {C : Type u₁} [Category.{v₁} C]

/-- A **natural isomorphism** from `F` to `G`, for strictly unitary lax 2-functors from a category
to the Burnside category: a bijection from the set `F x` to the set `G x` for every object `x`, and
a bijection from the correspondence `F f` to the correspondence `G f` for every morphism `f`, which
commute with the source maps, with the target maps and with the maps `F g ×_{F y} F f → F (g ∘ f)`
of composable morphisms `f : x ⟶ y` and `g : y ⟶ z`.

See more: lawson-lipshitz-sarkar-burnside p.38
Convention: for functors on any category, not on the cube alone; the bijections are given for the identities too, where the conditions determine them. -/
structure NaturalIso (F G : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) where
  /-- The bijection of the sets of an object. -/
  obj : ∀ x : C, (F.obj ⟨x⟩).carrier ≃ (G.obj ⟨x⟩).carrier
  /-- The bijection of the correspondences of a morphism. -/
  map : ∀ {x y : C} (f : x ⟶ y), (F.map f.toLoc).carrier ≃ (G.map f.toLoc).carrier
  /-- The bijections commute with the source maps. -/
  source_map : ∀ {x y : C} (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
    (G.map f.toLoc).source (map f a) = obj x ((F.map f.toLoc).source a)
  /-- The bijections commute with the target maps. -/
  target_map : ∀ {x y : C} (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
    (G.map f.toLoc).target (map f a) = obj y ((F.map f.toLoc).target a)
  /-- The bijections commute with the composition of elements. -/
  map_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (b : (F.map g.toLoc).carrier)
    (a : (F.map f.toLoc).carrier) (h : (F.map f.toLoc).target a = (F.map g.toLoc).source b),
    map (f ≫ g) ((F.mapComp f.toLoc g.toLoc).toEquiv ⟨(b, a), h⟩) =
      (G.mapComp f.toLoc g.toLoc).toEquiv
        ⟨(map g b, map f a), by rw [target_map, source_map, h]⟩

end Published3.BurnsideFunctor
