import Canon.HigherCat.SegalSpace
import Canon.Lemmas.Links2.SegalSpace.FiberInStages
import Canon.Published2.SegalSpace.UnderSlice

/-!
# The fibres of the under-slice

Let `x` and `y` be objects of a Segal space `X`.  The arrows of `X` that start at `x` are the points
of the under-slice `X_{x/}`, and those of them that end at `y` form the fibre over `y` of its
projection to `X`.  This fibre is the space of arrows from `x` to `y`.

## Main definitions

* `Published2.SegalSpace.under.fiber X x y`: the fibre.
* `Published2.SegalSpace.under.fiberIso X x y`: the isomorphism of the homotopy fibre of the
  projection of the under-slice with the space of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.SegalSpace

/-- The *fibre of the under-slice* of `x` over `y`, for two points `x` and `y` of the space `X_0` of a
simplicial space `X`: the homotopy fibre over `y` of the projection of `X_{x/}` to `X` in level `0`.
Its points are the arrows of `X` that start at `x` and end at `y`, up to paths: the fibre is
`{x} ×ʰ X_1 ×ʰ {y}`, with homotopy fibre products over `X_0`, the space of arrows from `x` to `y`.

See more: lurie-htt p.78
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: for simplicial spaces in place of simplicial sets, so that the fibre is the homotopy fibre `hoFiber`. -/
noncomputable abbrev under.fiber (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  hoFiber ((under.proj X x).app (op ⦋0⦌)) y

/-- The canonical isomorphism of the fibre of the under-slice of `x` over `y` with the space of arrows
from `x` to `y`.  A point of the fibre is a point `f` of `X_1` with a path from its source to `x` and
a path from its target to `y`; it goes to `f` with the pair of these two paths.

See more: lurie-htt p.78
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: for simplicial spaces in place of simplicial sets, so that the fibre is the homotopy fibre `hoFiber` and the space of arrows is `mapSpace`. -/
noncomputable def under.fiberIso (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    under.fiber X x y ≅ mapSpace X x y :=
  fiberInStages (s := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (t := X.map (SimplexCategory.δ 0).op) (by rw [SimplexCategory.δ_zero_eq_const])
    (SSet.const x) (SSet.const y)

end Published2.SegalSpace
