import Canon.HigherCat.PathSpace
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The mapping path fibration of a map of simplicial sets

A map `f : X → Y` of simplicial sets is an equivalence followed by a fibration when `Y` and `X` are
Kan complexes.  The simplicial set in between is the mapping path space `P_f`, whose simplices are a
simplex of `X` together with a path of `Y` that starts at its image.

## Main definitions

* `Published2.SimplicialPathFibration.space f`: the mapping path space `P_f`.
* `Published2.SimplicialPathFibration.endPoint f`: the path fibration `P_f → Y`, the end of the
  path.
* `Published2.SimplicialPathFibration.constPaths f`: the inclusion `X → P_f` by constant paths.
-/

universe u

open CategoryTheory Limits

namespace Published2.SimplicialPathFibration

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- The **mapping path space** `P_f` of a map `f : X → Y` of simplicial sets: the pullback of `f`
along the map `Y^Δ[1] → Y` that sends a path to its start.  So its simplices are the pairs of a
simplex `x` of `X` and a path of `Y` from `f x` to anywhere.

See more: standard textbooks
Convention: a path is a map from the standard 1-simplex and starts at its vertex `0`; the factorisation of `f` through `P_f` is an equivalence followed by a fibration for Kan complexes `X` and `Y`. -/
noncomputable def space : SSet.{u} :=
  pullback f (HigherCat.pathSpace.ev Y 0)

/-- The **path fibration** `P_f → Y` of a map `f : X → Y` of simplicial sets: it sends a pair of a
simplex of `X` and a path of `Y` to the end of the path.

See more: standard textbooks -/
noncomputable def endPoint : space f ⟶ Y :=
  pullback.snd _ _ ≫ HigherCat.pathSpace.ev Y 1

/-- The inclusion `X → P_f` of the source of a map `f : X → Y` of simplicial sets in its mapping
path space: it sends a simplex `x` to the pair of `x` and the constant path at `f x`.

See more: standard textbooks -/
noncomputable def constPaths : X ⟶ space f :=
  pullback.lift (𝟙 X) (f ≫ HigherCat.pathSpace.const Y) (by
    rw [Category.assoc, HigherCat.pathSpace.const_ev, Category.id_comp, Category.comp_id])

end Published2.SimplicialPathFibration
