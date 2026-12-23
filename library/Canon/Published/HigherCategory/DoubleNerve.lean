/-
The nerve of a strict 2-category, a simplicial object in simplicial sets.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The double nerve of a strict 2-category

A strict 2-category `B` has a nerve with two simplicial directions. Its cells of index `(a, b)` are
the strings of `a` composable arrows in which an arrow from `x` to `y` is a chain of `b` composable
2-morphisms between 1-morphisms from `x` to `y`; such chains are composed horizontally.

* `Published.HigherCategory.ChainCategory B n` is the category of these arrows, with the objects
  of `B`.
* `Published.HigherCategory.doubleNerve B` is the nerve, a simplicial object in simplicial sets.
-/

open CategoryTheory Bicategory Opposite

universe w v u

namespace Published.HigherCategory

/-- The objects of a 2-category `B`, as objects of the category whose arrows are the chains of `n`
composable 2-morphisms. -/
def ChainCategory (B : Type u) (_n : SimplexCategory) : Type u := B

namespace ChainCategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The horizontal composite of two chains of 2-morphisms of the same length. A chain of `n`
composable 2-morphisms between 1-morphisms from `x` to `y` is a functor from `[n]` to the category
of 1-morphisms from `x` to `y`. -/
@[simps]
def hcomp {n : SimplexCategory} {x y z : B} (F : Fin (n.len + 1) ⥤ (x ⟶ y))
    (G : Fin (n.len + 1) ⥤ (y ⟶ z)) : Fin (n.len + 1) ⥤ (x ⟶ z) where
  obj i := F.obj i ≫ G.obj i
  map {i j} f := F.map f ▷ G.obj i ≫ F.obj j ◁ G.map f
  map_comp f g := by simp [whisker_exchange_assoc]

section Strict

variable [Strict B] {n : SimplexCategory} {x y z t : B}

/-- The constant chain at the identity is a left unit of the horizontal composition. -/
theorem id_hcomp (F : Fin (n.len + 1) ⥤ (x ⟶ y)) :
    hcomp ((Functor.const _).obj (𝟙 x)) F = F :=
  CategoryTheory.Functor.ext (fun i => Strict.id_comp (F.obj i)) fun i j f => by
    simp only [hcomp_map, Functor.const_obj_map, Functor.const_obj_obj, id_whiskerRight,
      Category.id_comp, id_whiskerLeft, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
    rfl

/-- The constant chain at the identity is a right unit of the horizontal composition. -/
theorem hcomp_id (F : Fin (n.len + 1) ⥤ (x ⟶ y)) :
    hcomp F ((Functor.const _).obj (𝟙 y)) = F :=
  CategoryTheory.Functor.ext (fun i => Strict.comp_id (F.obj i)) fun i j f => by
    simp only [hcomp_map, Functor.const_obj_map, Functor.const_obj_obj, whiskerLeft_id,
      Category.comp_id, whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
    rfl

/-- The horizontal composition of chains is associative. -/
theorem hcomp_assoc (F : Fin (n.len + 1) ⥤ (x ⟶ y)) (G : Fin (n.len + 1) ⥤ (y ⟶ z))
    (H : Fin (n.len + 1) ⥤ (z ⟶ t)) : hcomp (hcomp F G) H = hcomp F (hcomp G H) :=
  CategoryTheory.Functor.ext (fun i => Strict.assoc (F.obj i) (G.obj i) (H.obj i)) fun i j f => by
    simp [hcomp, Strict.associator_eqToIso]

/-- The category with the objects of a strict 2-category whose arrows are the chains of `n`
composable 2-morphisms. Chains are composed horizontally, and the identity of `x` is the constant
chain at the identity 1-morphism of `x`. -/
instance (n : SimplexCategory) : Category (ChainCategory B n) where
  Hom (x y : B) := Fin (n.len + 1) ⥤ (x ⟶ y)
  id (x : B) := (Functor.const _).obj (𝟙 x)
  comp F G := hcomp F G
  id_comp F := id_hcomp F
  comp_id F := hcomp_id F
  assoc F G H := hcomp_assoc F G H

end Strict

end ChainCategory

variable (B : Type u) [Bicategory.{w, v} B] [Strict B]

/-- A strict 2-category as a simplicial object in categories. In degree `n` it has the chains of `n`
composable 2-morphisms as arrows, and a monotone map `[m] → [n]` reindexes them. -/
def chainFunctor : SimplexCategoryᵒᵖ ⥤ Cat.{max v w, u} where
  obj n := Cat.of (ChainCategory B n.unop)
  map {m n} φ := Functor.toCatHom
    { obj (x : B) := x
      map {x y : B} (F : Fin (m.unop.len + 1) ⥤ (x ⟶ y)) :=
        φ.unop.toOrderHom.monotone.functor ⋙ F }

/-- The *nerve of a strict 2-category* `B`, with two simplicial directions: a cell of index `(a, b)`
is a string of `a` composable arrows, each a chain of `b` composable 2-morphisms of `B`. So the
first direction is that of the 1-morphisms and the second that of the 2-morphisms.

See more: johnson-freyd-scheimbauer-oplax-transformations p.22
Convention: the simplicial set in degree `a` of the first direction has the cells of index `(a, b)` as its simplices of degree `b`. -/
def doubleNerve : SimplicialObject SSet.{max u v w} :=
  (chainFunctor B ⋙ nerveFunctor).flip

end Published.HigherCategory
