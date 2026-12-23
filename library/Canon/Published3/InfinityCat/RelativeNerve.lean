/-
The relative nerve as a functor of the diagram, and the last value of a simplex.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The relative nerve as a functor, and the last value of its simplices

The relative nerve of a diagram `F` of simplicial sets on `I` depends functorially on `F`. A simplex
of it has a *last value*, a simplex of the value of `F` at the last object of its chain. By the last
value the fibre over an object `i` is the value `F i`, and an edge is coCartesian exactly when its
last value is an equivalence.

## Main definitions

* `Published3.relativeNerveFunctor`: the relative nerve as a functor to simplicial sets over `N(I)`.
* `Published3.relativeNerve.lastValue`: the last value of a simplex of the relative nerve.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3

open Export (relativeNerve RelativeNerveSimplex)

noncomputable section

variable {I : Type u} [SmallCategory I]

variable (I) in
/-- The *relative nerve functor*, from the diagrams of simplicial sets on `I` to the simplicial sets
over the nerve of `I`. It sends a diagram `F` to its relative nerve with the projection to the nerve
of `I`. It sends a natural transformation `α` to the map that keeps the chain of a simplex and
applies `α` to the simplices of the values.

See more: lurie-htt p.214 -/
def relativeNerveFunctor : (I ⥤ SSet.{u}) ⥤ Over (nerve I) where
  obj F := Over.mk (relativeNerve.proj F)
  map α := Over.homMk (InfinityCat.Monadicity.nerveMapNat α)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The *last value* of an `n`-simplex `s` of the relative nerve of `F`: the part of `s` that
belongs to the whole of `[n]`, an `n`-simplex of the value of `F` at the last object of the chain of
`s`. If `s` is an edge over `g : i ⟶ j` from a vertex `x` of `F i` to a vertex `y` of `F j`, this is
the edge of `F j` from `F g x` to `y` that `s` determines.

See more: lurie-htt p.217 ; lurie-htt p.213 -/
def relativeNerve.lastValue {F : I ⥤ SSet.{u}} {n : SimplexCategory} (s : RelativeNerveSimplex F n) :
    (F.obj (s.chain.obj (Fin.last n.len))).obj (op n) :=
  s.family n (𝟙 n)

end

end Published3
