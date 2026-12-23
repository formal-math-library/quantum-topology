/-
Source, target and identities in an n-fold Segal space.
-/
import Canon.Lemmas.HigherCat.CellBoundary

/-!
# The globular space of an n-fold Segal space

The `k`-morphisms of an `n`-fold Segal space `X` are the points of the space `X_{1,…,1,0,…,0}` with
`k` ones.  A `(k + 1)`-morphism has a source and a target, which are `k`-morphisms, and a
`k`-morphism has an identity, which is a `(k + 1)`-morphism.

## Main definitions

* `Published3.GlobularSpace.source X k`, `Published3.GlobularSpace.target X k`: the source and the
  target of the `(k + 1)`-morphisms.
* `Published3.GlobularSpace.identity X k`: the identities of the `k`-morphisms.
-/

universe u

open CategoryTheory Opposite HigherCat CubeBoundary

namespace Published3.GlobularSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (k : ℕ)

/-- The map of spaces that sends every `(k + 1)`-morphism of an `n`-fold Segal space to its source,
a `k`-morphism.  It is the face map at the vertex `0` in the direction number `k + 1`, in which the
indices of the two spaces differ.

See more: dhjnppry-classification-fusion-2 p.15
See more: calaque-scheimbauer-infinity-n-cobordisms p.13
Convention: stated for every `n`-uple simplicial space; for `k ≥ n` the two spaces are the same and the map is the identity. -/
def source : X.obj (op (cellIndex n (k + 1))) ⟶ X.obj (op (cellIndex n k)) :=
  X.map (sideIndex k 0).op

/-- The map of spaces that sends every `(k + 1)`-morphism of an `n`-fold Segal space to its target,
a `k`-morphism: the face map at the vertex `1` in the direction number `k + 1`.

See more: dhjnppry-classification-fusion-2 p.15
See more: calaque-scheimbauer-infinity-n-cobordisms p.13
Convention: stated for every `n`-uple simplicial space; for `k ≥ n` the two spaces are the same and the map is the identity. -/
def target : X.obj (op (cellIndex n (k + 1))) ⟶ X.obj (op (cellIndex n k)) :=
  X.map (sideIndex k 1).op

/-- The map of spaces that sends every `k`-morphism of an `n`-fold Segal space to its identity, a
`(k + 1)`-morphism: the degeneracy map in the direction number `k + 1`.

See more: dhjnppry-classification-fusion-2 p.15
Convention: stated for every `n`-uple simplicial space; for `k ≥ n` the two spaces are the same and the map is the identity. -/
def identity : X.obj (op (cellIndex n k)) ⟶ X.obj (op (cellIndex n (k + 1))) :=
  X.map (projIndex k).op

end Published3.GlobularSpace
