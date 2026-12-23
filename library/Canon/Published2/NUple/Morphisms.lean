import Canon.HigherCat.InvertibleTheory

/-!
# The morphisms of one dimension of a higher category

The `j`-morphisms of an n-uple simplicial space `X` are the points of its level `(1, …, 1, 0, …, 0)`
with `j` entries `1`.  They are composed in the simplicial space in which the last of these entries
varies, and a map of n-uple simplicial spaces acts on it.

## Main definitions

* `Published2.NUple.morphisms j n`: the simplicial space of `j`-morphisms, as a functor.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.NUple

/-- The simplicial space of the **`j`-morphisms** of an n-uple simplicial space `X`, as a functor of
`X`.  Its level `a` is `X_{1, …, 1, a, 0, …, 0}`, with `j - 1` entries `1`: its objects are the
`(j - 1)`-morphisms of `X` and its arrows the `j`-morphisms.  A map of n-uple simplicial spaces acts
on it through its components at these levels.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13
Convention: meant for `0 < j ≤ n`; outside this range the simplicial space is constant. -/
def morphisms (j n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ SimplicialObject SSet.{u} where
  obj X := X.cellLine j
  map f :=
    { app a := f.app _
      naturality _ _ _ := f.naturality _ }

end Published2.NUple
