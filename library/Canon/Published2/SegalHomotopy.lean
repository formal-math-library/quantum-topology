/-
The morphisms of the homotopy category of a Segal space that arrows and their homotopy classes give.
-/
import Canon.HigherCat.HoInvertible
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Morphisms of the homotopy category of a Segal space

The homotopy category of a Segal space has the points of the space of objects as objects and the
path components of the mapping spaces as morphisms.  So a path component of the mapping space from
`x` to `y` is a morphism from `x` to `y`, and an arrow, a point of the space `X₁`, has a class
`[f]`, a morphism from its source to its target.

## Main definitions

* `Published2.SegalHomotopy.classHom c`: the morphism that is the path component `c`.
* `Published2.SegalHomotopy.edgeHom X f`: the morphism that is the class of the arrow `f`.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.SegalHomotopy

open HigherCat NUpleSimplicialSpace

/-- The **morphism of the homotopy category given by a path component** `c` of the mapping space
from `x` to `y`: the class `[a]` of any arrow `a` of the component `c`.  In a Segal space every
morphism from `x` to `y` is given by exactly one path component.

See more: rezk-model-homotopy-theory p.13
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: stated for every (n+1)-uple simplicial space, with the space of objects of its n-uple simplicial space of arrows as mapping space; the source takes a Segal space, the case `n = 0`. -/
noncomputable def classHom {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) : hoCat.mk x ⟶ hoCat.mk y :=
  SSet.π₀.lift (fun a => hoCat.homMk (x := x) (y := y) a)
    (fun _ _ e => hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (SSet.π₀.sound e))) c

/-- The **morphism of the homotopy category given by an arrow** `f` of a Segal space `X`, a point of
the space `X₁`: the class `[f]` of `f`, from the source of `f` to the target of `f`.  It is the path
component, in the mapping space from the source to the target, of the point that consists of `f` and
two constant paths.

See more: lurie-classification-tft-cobordism-hypothesis p.30
See more: lurie-classification-tft-cobordism-hypothesis p.30
See more: calaque-scheimbauer-infinity-n-cobordisms p.7
Convention: stated for every simplicial space; the source takes a Segal space. -/
noncomputable def edgeHom (X : SimplicialObject SSet.{u}) (f : (X _⦋1⦌) _⦋0⦌) :
    hoCat.mk (X := ofSimplicial.obj X) (edgeSource X f) ⟶ hoCat.mk (edgeTarget X f) :=
  hoClass X f

end Published2.SegalHomotopy
