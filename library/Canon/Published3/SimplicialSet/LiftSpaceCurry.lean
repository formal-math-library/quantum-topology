/-
Maps into spaces of lifts.
-/
import Canon.Export.Higher.LiftSpace
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Maps into spaces of lifts

The simplicial set `Map_T(S, X)` of lifts of `p : S ⟶ T` along `q : X ⟶ T` is
`Export.liftSpace p q`. It has a universal property: maps `W ⟶ Map_T(S, X)` are the same as maps
`S ⊗ W ⟶ X` over `T`.

## Main definitions

* `Published3.LiftSpace.curry p q h hh`: the map `W ⟶ Map_T(S, X)` that corresponds to `h`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Published3.LiftSpace

variable {S T X W : SSet.{u}}

/-- The map `W ⟶ Map_T(S, X)` to the simplicial set of lifts of `p : S ⟶ T` along `q : X ⟶ T`
that is **induced by a map** `h : S ⊗ W ⟶ X` over `T`, by currying.  It sends a simplex
`w : Δ[n] ⟶ W` to the map `S ⊗ Δ[n] ⟶ X` over `T` that is `h` after `w`.

See more: standard textbooks -/
noncomputable def curry (p : S ⟶ T) (q : X ⟶ T) (h : S ⊗ W ⟶ X) (hh : h ≫ q = fst S W ≫ p) :
    W ⟶ Export.liftSpace p q :=
  InfinityCat.mapOver.curry p q h hh

end Published3.LiftSpace
