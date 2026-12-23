import Canon.Published2.Graph.Tree

/-!
# Group actions on graphs

A group acts on a graph by automorphisms.  An inversion is an element of the group that takes an
oriented edge to its reverse.

## Main definitions

* `Published2.Graph.IsAction G Γ`: the group `G` acts on the graph `Γ`.
* `Published2.Graph.ActsWithoutInversions G Γ`: it does so without inversions.
* `Published2.Graph.IsEdgeFreeTree G Γ`: it does so, `Γ` is a tree, and only the unit fixes an edge.
-/

namespace Published2.Graph

variable {V L : Type*} (G : Type*) [Group G] [MulAction G V] [MulAction G L]

/-- The group `G` **acts on the graph** `Γ`: it acts on the vertices and on the oriented edges, so
that the end of an edge goes to the end of its image, and the reverse of an edge to the reverse of
its image.

Original citation: Serre, Trees.
See more: Bays, Geometrische Gruppentheorie I (lecture notes, 2022-23), Definition 2.6; Diekert and
Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297 -/
structure IsAction (Γ : LinkGraph V L) : Prop where
  target_smul (g : G) (e : L) : Γ.target (g • e) = g • Γ.target e
  reverse_smul (g : G) (e : L) : Γ.reverse (g • e) = g • Γ.reverse e

/-- The group `G` acts on the graph `Γ` **without inversions**: no element of `G` takes an oriented
edge to its reverse.

Original citation: Serre, Trees.
See more: Bays, Geometrische Gruppentheorie I (lecture notes, 2022-23), Definition 2.6; Diekert and
Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297 -/
structure ActsWithoutInversions (Γ : LinkGraph V L) : Prop extends IsAction G Γ where
  smul_ne_reverse (g : G) (e : L) : g • e ≠ Γ.reverse e

/-- The graph `Γ` is a tree on which the group `G` acts without inversions and **freely on the
edges**: the stabilisers of the edges are trivial.

Original citation: Serre, Trees.
See more: Guirardel and Levitt, JSJ decompositions of groups, arXiv:1602.05139, Introduction (free
splittings) -/
structure IsEdgeFreeTree (Γ : LinkGraph V L) : Prop extends IsTree Γ, ActsWithoutInversions G Γ where
  eq_one_of_smul_eq (g : G) (e : L) : g • e = e → g = 1

end Published2.Graph
