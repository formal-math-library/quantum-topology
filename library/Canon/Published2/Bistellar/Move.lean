import Canon.Topology.PiecewiseLinear.Bistellar

/-!
# Bistellar moves

A bistellar move of dimension `n` replaces some of the `n`-simplices of a complex, a copy of a part
of the boundary of the `(n + 1)`-simplex, by the others.  It is given by a partition of the
`n + 2` vertices of that simplex into two sets `A` and `B`: the `n`-simplices opposite to the
vertices in `B` go, those opposite to the vertices in `A` come.

## Main definitions

* `Published2.Bistellar.Supports`: the complex admits the move along `(A, B)`.
* `Published2.Bistellar.IsMove`: one complex arises from another by the move along `(A, B)`.
-/

namespace Published2.Bistellar

variable {V : Type*} [DecidableEq V]

/-- The complex `K` *supports the bistellar move of dimension `n` along* `(A, B)`, for finite sets
`A` and `B` of vertices: they are disjoint and have `n + 2` elements together, `A` is a simplex of
`K`, `B` is non-empty and not a simplex of `K`, and the link of `A` consists of the non-empty
proper subsets of `B`.

Then the `n`-simplices of `K` through `A` are the sets `(A ∪ B) ∖ {b}` for `b` in `B`.  The move
removes them, with `A`, and puts in the sets `(A ∪ B) ∖ {a}` for `a` in `A`; it is
`PreAbstractSimplicialComplex.bistellarFlip`.  With `p` elements in `B` it is a
`(p, n + 2 - p)`-move.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: standard textbooks
See more: W. B. R. Lickorish, Simplicial moves on complexes and manifolds (1999), definition of the bistellar move of a simplex `A` whose link is the boundary of `B`
Convention: the part that is removed is the whole star of `A`, and `B` is no simplex, so that the complex with the other part in its place is a simplicial complex without repeated simplices; `K` is any complex, the sources' being triangulated manifolds. -/
def Supports (K : PreAbstractSimplicialComplex V) (n : ℕ) (A B : Finset V) : Prop :=
  K.IsBistellarPair A B ∧ A.card + B.card = n + 2

/-- The complex `L` arises from the complex `K` by the *bistellar move*, or Pachner move, of
dimension `n` along `(A, B)`: `K` supports this move, and in `L` the `n`-simplices `(A ∪ B) ∖ {a}`
for `a` in `A` have taken the place of the `n`-simplices `(A ∪ B) ∖ {b}` for `b` in `B`.  Both parts
are copies of parts of the boundary of the `(n + 1)`-simplex, which they make up together.  With `p`
elements in `B` it is a `(p, n + 2 - p)`-move.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: standard textbooks
Convention: both complexes are made of sets in `V`, so the new part is glued in with the old vertices, and with one new vertex if `B` has a single element; `K` is any complex, the sources' being triangulated manifolds. -/
def IsMove (K : PreAbstractSimplicialComplex V) (n : ℕ) (A B : Finset V)
    (L : PreAbstractSimplicialComplex V) : Prop :=
  Supports K n A B ∧ L = K.bistellarFlip A B

end Published2.Bistellar
