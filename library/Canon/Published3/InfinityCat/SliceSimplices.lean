/-
The slice of a simplicial set over a vertex, described without joins.
-/
import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.Published3.InfinityCat.SimplicesOver

/-!
# The slice over a vertex by simplices

The slice of a simplicial set `C` over a vertex `x` is defined by joins: an `n`-simplex is a map
from the join of the `n`-simplex and the point to `C` that is `x` on the point. As this join is the
simplex of dimension `n + 1`, it gives a simplex of `C` with last vertex `x`.

## Main definition

* `Published3.sliceToSimplices x`: the isomorphism from the slice to the simplices over `x`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace Published3

universe u

/-- The **isomorphism** from the slice over a vertex `x` of a simplicial set `C` to the simplicial
set of the simplices over `x`: a map from the join of the `n`-simplex and the point to `C` goes to
the simplex of dimension `n + 1` of `C` that it is.

See more: groth-short-course p.30
Convention: for every simplicial set `C`; given as a map, which is an isomorphism. -/
noncomputable def sliceToSimplices {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.sliceOverVertex x ⟶ simplicesOver x where
  app n := ↾fun η => ⟨η.1.app (op (WithInitial.of ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0), by
    refine (η.2 (op (WithInitial.of ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)).trans ?_
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    exact Functor.map_id_apply C _ _⟩
  naturality _ _ _ := rfl

end Published3
