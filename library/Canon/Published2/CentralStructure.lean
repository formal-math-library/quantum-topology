/-
Central structures on a monoidal functor from a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Central structures

Let `F : B ⥤ D` be a monoidal functor from a braided monoidal category, for instance the inclusion
of the trivial component of a graded category.  A central structure on `F` lets the objects `F x`
pass all objects of `D`, as the braiding of `B` lets them pass each other.

## Main definition

* `Published2.CentralStructure F`: the central structures on `F`.
-/

namespace Published2

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

/-- A *central structure* on a monoidal functor `F : B ⥤ D` from a braided monoidal category `B`:
half-braidings `y ⊗ F x ≅ F x ⊗ y` of all objects `y` of `D` with the objects `F x`, natural in `y`
and `x`, that satisfy the two hexagon axioms and for `y = F x'` are the image of the braiding of
`B`.  In other words, a braided functor from `B` to the centre of `D` that lifts `F`.

See more: dgno-braided-fusion-i p.93 ; dgno-braided-fusion-i p.95 ; egno-tensor-categories p.229
Convention: the centre is formed by half-braidings `y ⊗ z ≅ z ⊗ y`, where `z` is the central object; the lift is given by its half-braidings on the objects `F x` themselves. -/
structure CentralStructure {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : B ⥤ D) [F.Monoidal] where
  /-- The half-braiding. -/
  iso (y : D) (x : B) : y ⊗ F.obj x ≅ F.obj x ⊗ y
  /-- It is natural in both objects. -/
  iso_naturality {y y' : D} (g : y ⟶ y') {x x' : B} (f : x ⟶ x') :
    (g ⊗ₘ F.map f) ≫ (iso y' x').hom = (iso y x).hom ≫ (F.map f ⊗ₘ g)
  /-- The first hexagon: `y ⊗ y'` passes `F x` one factor after the other. -/
  iso_tensor (y y' : D) (x : B) :
    (iso (y ⊗ y') x).hom = (α_ y y' (F.obj x)).hom ≫ y ◁ (iso y' x).hom ≫
      (α_ y (F.obj x) y').inv ≫ (iso y x).hom ▷ y' ≫ (α_ (F.obj x) y y').hom
  /-- The second hexagon: `y` passes `F (x ⊗ x')` one factor after the other. -/
  tensor_iso (y : D) (x x' : B) :
    y ◁ μ F x x' ≫ (iso y (x ⊗ x')).hom =
      (α_ y (F.obj x) (F.obj x')).inv ≫ (iso y x).hom ▷ F.obj x' ≫
        (α_ (F.obj x) y (F.obj x')).hom ≫ F.obj x ◁ (iso y x').hom ≫
          (α_ (F.obj x) (F.obj x') y).inv ≫ μ F x x' ▷ y
  /-- On the objects of `B` it is the braiding of `B`. -/
  iso_obj (x x' : B) :
    (iso (F.obj x) x').hom ≫ μ F x' x = μ F x x' ≫ F.map (β_ x x').hom

end Published2
