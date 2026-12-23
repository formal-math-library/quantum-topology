import Canon.SimplicialComplex.Stellar

/-!
# Stellar moves of simplicial complexes

A stellar move changes a simplicial complex by a stellar subdivision on one of its simplices, or
undoes such a subdivision.  The move is given by its simplex, its vertex and its direction.

## Main definitions

* `Published2.StellarMove.Move`: the stellar moves of complexes with vertices in a given type.
* `Published2.StellarMove.Move.Takes m K L`: the move `m` can be made on `K`, and gives `L`.
-/

namespace Published2.StellarMove

/-- A **stellar move** of simplicial complexes with vertices in `V`: the stellar subdivision on the
simplex `s` with the new vertex `a`, or the inverse of this subdivision, the weld, which removes the
vertex `a` and restores the simplex `s`.  On which complexes a move can be made, and what it makes
of them, is said by `Move.Takes`.

See more: barrett-westbury-pl-invariants p.17
See more: standard textbooks -/
inductive Move (V : Type*) where
  /-- The stellar subdivision on `s` with the new vertex `a`. -/
  | subdivide (s : Finset V) (a : V)
  /-- The inverse of the stellar subdivision on `s` with the new vertex `a`. -/
  | weld (s : Finset V) (a : V)

/-- The stellar move `m` **takes** the complex `K` to the complex `L`.  For the subdivision on `s`
with the new vertex `a` this means that `s` is a simplex of `K`, that `a` is not a vertex of `K`,
and that `L` is the stellar subdivision of `K` on `s` with the vertex `a`.  The weld takes `K` to
`L` when that subdivision takes `L` to `K`.

See more: barrett-westbury-pl-invariants p.17
See more: standard textbooks -/
def Move.Takes {V : Type*} [DecidableEq V] :
    Move V → PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex V → Prop
  | .subdivide s a, K, L => s ∈ K.faces ∧ a ∉ K.vertices ∧ L = K.stellarSubdivisionB s a
  | .weld s a, K, L => s ∈ L.faces ∧ a ∉ L.vertices ∧ K = L.stellarSubdivisionB s a

end Published2.StellarMove
