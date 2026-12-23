/-
Stellar exchanges and bistellar moves of abstract simplicial complexes.
-/
import Canon.Published3.SimplicialComplex.Join
import Canon.SimplicialComplex.Stellar
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Stellar exchanges

A complex is Mathlib's `PreAbstractSimplicialComplex V`: a set of nonempty finite sets of vertices,
the simplices, that contains the nonempty subsets of its members.

## Main definitions

* `Published3.simplexBoundary`: the boundary `∂A` of the simplex on the vertices `A`.
* `Published3.IsExchangePair`, `Published3.exchange`: the stellar exchange `κ(A, B)`, which puts
  `∂A * B * L` in the place of `A * ∂B * L`.
* `Published3.IsBistellarPair`: the exchanges that are bistellar moves.
* `Published3.IsStellarStep`, `Published3.StellarEquivalent`: stellar subdivisions and stellar
  equivalence.
* `Published3.BistellarEquivalent`: bistellar equivalence.
-/

namespace Published3

variable {V : Type*}

/-- The boundary `∂A` of the simplex with the vertices `A`: the complex of its proper faces, the
nonempty subsets of `A` other than `A` itself.

Convention: the empty simplex is left out, as in Mathlib, so the boundary of a point has no simplices.

See more: barrett-westbury-pl-invariants p.17
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7 -/
def simplexBoundary (A : Finset V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ⊂ A}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, lt_of_le_of_lt hts hs.2⟩⟩

variable [DecidableEq V]

/-- The stellar exchange `κ(A, B)` can be made in the complex `K`: `A` is a simplex of `K`, the
nonempty set `B` of vertices is not, and the link of `A` is the join `∂B * L` for a complex `L`
without vertices in `B`.

See more: standard notion (Lickorish, Simplicial moves on complexes and manifolds, §5; Pachner, P.L. homeomorphic manifolds are equivalent by elementary shellings) -/
structure IsExchangePair (K : PreAbstractSimplicialComplex V) (A B : Finset V) : Prop where
  /-- The set `A` is a simplex. -/
  mem : A ∈ K.faces
  /-- The set `B` has a member. -/
  nonempty : B.Nonempty
  /-- The set `B` is no simplex. -/
  notMem : B ∉ K.faces
  /-- The link of `A` is the join of `∂B` with a complex that has no vertex in `B`. -/
  exists_link_eq : ∃ L : PreAbstractSimplicialComplex V,
    Disjoint L.vertices B ∧ K.link A = join (simplexBoundary B) L

/-- The complex that the stellar exchange `κ(A, B)` makes of the complex `K`.  The simplices that
contain `A` are removed, and the join `∂A * B * L` is put in, where `L` consists of the simplices of
the link of `A` that are disjoint from `B`: a nonempty set `t` of vertices that does not contain `A`
is a simplex of `∂A * B * L` when its part outside `A ∪ B` is empty or forms a simplex with `A`.

Convention: the source exchanges pairs with `Published3.IsExchangePair`; the same formula is used for all sets `A` and `B`.

See more: standard notion (Lickorish, Simplicial moves on complexes and manifolds, §5; Pachner, P.L. homeomorphic manifolds are equivalent by elementary shellings) -/
def exchange (K : PreAbstractSimplicialComplex V) (A B : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {t | t ∈ K.faces ∧ ¬ A ⊆ t} ∪
    {t | t.Nonempty ∧ ¬ A ⊆ t ∧ A ∪ t \ (A ∪ B) ∈ K.faces}
  isRelLowerSet_faces := by
    rintro t (⟨ht, hA⟩ | ⟨hn, hA, ht⟩)
    · exact ⟨(K.isRelLowerSet_faces ht).1, fun u hu hne =>
        Or.inl ⟨(K.isRelLowerSet_faces ht).2 hu hne, fun h => hA (h.trans hu)⟩⟩
    · refine ⟨hn, fun u hu hne => Or.inr ⟨hne, fun h => hA (h.trans hu), ?_⟩⟩
      refine (K.isRelLowerSet_faces ht).2
        (Finset.union_subset_union_right (Finset.sdiff_subset_sdiff hu le_rfl)) ?_
      have hA' : A.Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun h => hA (h ▸ Finset.empty_subset _)
      exact hA'.mono Finset.subset_union_left

/-- The exchange `κ(A, B)` is a bistellar move of the complex `K` in dimension `n`: the nonempty set
`B` is no simplex of `K`, the link of the simplex `A` is the boundary `∂B`, and `A` and `B` have
together `n + 2` vertices.  So the move exchanges the `n`-balls `A * ∂B` and `∂A * B`.

See more: barrett-westbury-pl-invariants p.17
See more: douglas-reutter-fusion-2-categories-4-manifolds p.61 -/
structure IsBistellarPair (n : ℕ) (K : PreAbstractSimplicialComplex V) (A B : Finset V) :
    Prop where
  /-- The set `A` is a simplex. -/
  mem : A ∈ K.faces
  /-- The set `B` has a member. -/
  nonempty : B.Nonempty
  /-- The set `B` is no simplex. -/
  notMem : B ∉ K.faces
  /-- The link of `A` is the boundary of `B`. -/
  link_eq : K.link A = simplexBoundary B
  /-- There are `n + 2` vertices in all. -/
  card_add_card : A.card + B.card = n + 2

/-- A step of stellar equivalence: the complex `L` is a *stellar subdivision* of the complex `K`.
The star of a simplex `A` of `K`, the join of `A` with its link, is replaced by the join of the
boundary `∂A`, a new vertex `a` and the link.  At a vertex `A` this only renames `A` to `a`.

See more: standard notion (Lickorish, Simplicial moves on complexes and manifolds, §5)
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
def IsStellarStep (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ A ∈ K.faces, ∃ a ∉ K.vertices, L = K.stellarSubdivisionB A a

/-- Stellar equivalence of finite complexes: a finite zigzag of stellar subdivisions leads from `K`
to `L`.  The type of the vertices is infinite, so that new vertices are always at hand.

Convention: an infinite complex is equivalent to none.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
def StellarEquivalent [Infinite V] (K L : PreAbstractSimplicialComplex V) : Prop :=
  K.faces.Finite ∧ Relation.EqvGen IsStellarStep K L

/-- Bistellar equivalence of finite complexes in dimension `n`: a finite series of bistellar moves
on `n + 2` vertices leads from `K` to a complex that is isomorphic to `L`.  The type of the vertices
is infinite, so that new vertices are always at hand.

Convention: the source compares combinatorial `n`-manifolds; the same is said here of all finite complexes, and an infinite complex is equivalent to none.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: lackenby-algorithms-3-manifold-theory p.8 -/
def BistellarEquivalent [Infinite V] (n : ℕ) (K L : PreAbstractSimplicialComplex V) : Prop :=
  K.faces.Finite ∧ ∃ K', Relation.ReflTransGen (PreAbstractSimplicialComplex.IsBistellarMoveOfDim n)
    K K' ∧ K'.IsIsomorphic L

end Published3
