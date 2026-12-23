/-
Based spaces as spaces under the one-point space.
-/
import Canon.Topology.PointedTop

/-!
# Based spaces and spaces under the point

The category `PointedTop` of spaces with a chosen point is equivalent to the category
`PointedTopCat` of spaces under the one-point space, by functors which keep the space and the
point.

## Main definitions

* `PointedTop.equivPointedTopCat`: the equivalence with `PointedTopCat`.
-/

universe u

open CategoryTheory

noncomputable section

namespace PointedTop

/-- A based space as a space under the one-point space. -/
def toPointedTopCat : PointedTop.{u} ⥤ PointedTopCat.{u} where
  obj X := PointedTopCat.of X X.base
  map f := Under.homMk (TopCat.ofHom f.1) (by ext; exact f.2)

/-- A space under the one-point space as a based space. -/
def ofPointedTopCat : PointedTopCat.{u} ⥤ PointedTop.{u} where
  obj Y := ⟨Y.right, Y.pt⟩
  map g := ⟨g.right.hom, (congrArg (fun h => h.hom PUnit.unit) (Under.w g) :)⟩

/-- Based spaces are the same as spaces under the one-point space. -/
def equivPointedTopCat : PointedTop.{u} ≌ PointedTopCat.{u} where
  functor := toPointedTopCat
  inverse := ofPointedTopCat
  unitIso := NatIso.ofComponents (fun X => Iso.refl _) fun _ => rfl
  counitIso := NatIso.ofComponents
    (fun Y => Under.isoMk (Iso.refl _) (by ext ⟨⟩; rfl)) fun _ => Under.UnderMorphism.ext rfl
  functor_unitIso_comp _ := Under.UnderMorphism.ext rfl

end PointedTop

end
