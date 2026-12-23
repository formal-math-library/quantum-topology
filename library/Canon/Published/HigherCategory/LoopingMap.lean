import Canon.HigherCat.LoopingAt

/-!
# The map induced on loopings

A map `f : X ⟶ Y` of (n+1)-uple simplicial spaces carries the arrows of `X` from an object `x` to
itself to arrows of `Y` from the object `f(x)` to itself. So it induces a map from the looping of
`X` at `x` to the looping of `Y` at `f(x)`.

## Main definitions

* `Published.HigherCategory.loopingMap f x`: the map `Ω_x(X) ⟶ Ω_{f(x)}(Y)` induced by `f`.
-/

universe u

open CategoryTheory HigherCat NUpleSimplicialSpace

namespace Published.HigherCategory

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map `Ω_x(f) : Ω_x(X) ⟶ Ω_{f(x)}(Y)` of n-uple simplicial spaces that a map `f : X ⟶ Y` of
(n+1)-uple simplicial spaces induces on loopings, from the looping of `X` at an object `x` to the
looping of `Y` at the image of `x`. On the homotopy fibre products
`{x} ×ʰ X_{1, k} ×ʰ {x} ⟶ {f(x)} ×ʰ Y_{1, k} ×ʰ {f(x)}` it is the map given by `f` on the arrows
and on the two paths of objects.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: johnson-freyd-scheimbauer-oplax-transformations p.53
Convention: stated for every map of (n+1)-uple simplicial spaces, where the sources take (n+1)-fold Segal spaces, and for one looping; the target is looped at the image of the base object of the source. -/
noncomputable def loopingMap (f : X ⟶ Y) (x : X.Obj) :
    X.looping x ⟶ Y.looping (objMap f x) :=
  homSpaceMap f x x

end Published.HigherCategory
