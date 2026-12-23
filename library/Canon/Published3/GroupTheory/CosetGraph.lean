/-
Adjacency of cosets in the coset graph of a group.
-/
import Mathlib.GroupTheory.Coset.Defs

/-!
# The coset graph of a group

The cosets `g L` of a subgroup `L` of a group `G` are the vertices of a graph on which `G` acts
transitively.  An element `s` of `G` joins `g L` to `g s L` for every element `g` of `G`.

## Main definitions

* `Published3.AreJoinedCosets L S x y`: the cosets `x` and `y` of `L` are joined in the coset graph
  of the set `S`.
-/

namespace Published3

/-- The cosets `x` and `y` of the subgroup `L` of `G` are **joined in the coset graph** of the set
`S` of elements of `G`: for some `g` in `G` and some `s` in `S` one of them is `g L` and the other
one `g s L`. Here `g` may be any representative of its coset.

See more: standard notion (Barber, Dobson, Finding automorphism groups of double coset graphs and Cayley graphs
are equivalent, arXiv:2407.02316, Definition 2.10 (after Sabidussi, 1964))
Convention: a coset is joined to itself when `S` meets `L`. -/
def AreJoinedCosets {G : Type*} [Group G] (L : Subgroup G) (S : Set G) (x y : G ⧸ L) : Prop :=
  ∃ g : G, ∃ s ∈ S, (x = (g : G) ∧ y = (g * s : G)) ∨ (y = (g : G) ∧ x = (g * s : G))

end Published3
