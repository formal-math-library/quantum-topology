import Canon.Published2.Bistellar.Move
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Bistellar moves of oriented complexes

The boundary of the `(n + 1)`-simplex with ordered vertices is oriented: its facet opposite to the
`i`-th vertex, with the vertices in order, has the sign `(-1) ^ i`.  An oriented bistellar move
replaces a copy of some of these facets, with these signs, by the others, with the opposite signs.

## Main definitions

* `Published2.Bistellar.IsOrientedMove`: one oriented complex arises from another by an oriented
  bistellar move.
-/

namespace Published2.Bistellar

variable {V : Type*} [DecidableEq V]

/-- The complex `L` with the orientation `ω'` arises from the complex `K` with the orientation `ω`
by an *oriented bistellar move* of dimension `n`.

There are `n + 2` different vertices `p 0, …, p (n + 1)`, taken as the vertices of an
`(n + 1)`-simplex in this order, and a set `S` of its facets, named by the opposite vertices, such
that

* the facets in `S` are in `K`, and the move puts the others in their place, which gives `L`;
* the orientation of `K` is that of the boundary of the simplex on the facets in `S`: the facet
  opposite to `p i`, its vertices in order, has the sign `(-1) ^ i`;
* the orientation of `L` is the opposite one on the facets that are not in `S`;
* the two orientations agree on every `n`-simplex that `K` and `L` have in common.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: douglas-reutter-fusion-2-categories-4-manifolds p.85
Convention: `K` is any complex, in any dimension, on the realisation with the basis vectors as vertices; the order of the vertices `p i` is free, so both orientations of the simplex occur. -/
def IsOrientedMove {n : ℕ} {K L : PreAbstractSimplicialComplex V}
    (ω : K.realization.Orientation n) (ω' : L.realization.Orientation n) : Prop :=
  ∃ (p : Fin (n + 2) ↪ V) (S : Finset (Fin (n + 2))),
    Supports K n (Sᶜ.map p) (S.map p) ∧ L = K.bistellarFlip (Sᶜ.map p) (S.map p) ∧
    (∀ i ∈ S, ω.toFun (fun k => Finsupp.single (p (i.succAbove k)) 1) = (-1) ^ (i : ℕ)) ∧
    (∀ i ∉ S, ω'.toFun (fun k => Finsupp.single (p (i.succAbove k)) 1) = -(-1) ^ (i : ℕ)) ∧
    ∀ v, K.realization.IsOrderedFace v → L.realization.IsOrderedFace v → ω.toFun v = ω'.toFun v

end Published2.Bistellar
