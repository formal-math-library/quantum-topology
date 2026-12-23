import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# The Cayley graph of a group

The Cayley graph of a group relative to a family of its elements, as a graph with loops and multiple
edges.  Mathlib's `SimpleGraph.mulCayley` is the simple graph with the same vertices, in which two
vertices are adjacent if they are distinct and an edge joins them.

## Main definitions

* `Published2.Graph.cayley ν`: the Cayley graph relative to the elements `ν a`.
* `Published2.Graph.cayleyPath ν g w`: its edge path from the vertex `g` that reads the word `w`.
-/

namespace Published2.Graph

variable {ι G : Type*} [Group G] (ν : ι → G)

/-- The **Cayley graph** of the group `G` relative to the elements `ν a`: its vertices are the
elements of `G`, and it has an edge from `g` to `g * ν a` for each `g` and each `a`.  The oriented
edge `(g, a, true)` runs in this direction, and `(g, a, false)` in the opposite one.

See more: standard textbooks
Convention: the elements `ν a` may be any family; the graph is connected if they generate `G`. -/
def cayley : LinkGraph G (G × ι × Bool) where
  reverse e := (e.1, e.2.1, !e.2.2)
  reverse_reverse e := by simp
  reverse_ne e h := by simpa using congrArg (·.2.2) h
  target e := if e.2.2 then e.1 * ν e.2.1 else e.1

/-- The edge path in the Cayley graph that starts at the vertex `g` and reads the word `w`.  From a
vertex `h` the letter `(a, true)`, which stands for `ν a`, leads along the edge from `h` to
`h * ν a`, and the letter `(a, false)`, which stands for the inverse of `ν a`, leads back along the
edge from `h * (ν a)⁻¹` to `h`.

Original citation: Lyndon, Schupp, Combinatorial Group Theory.
See more: Bays, Geometrische Gruppentheorie I (lecture notes, 2022-23), Claim 3.20 (proof of Theorem
3.19); Meakin, Szakács, Inverse monoids and immersions of Δ-complexes, arXiv:1709.03887; Diekert,
Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297 -/
def cayleyPath : G → List (ι × Bool) → List (G × ι × Bool)
  | _, [] => []
  | g, (a, true) :: w => (g, a, true) :: cayleyPath (g * ν a) w
  | g, (a, false) :: w => (g * (ν a)⁻¹, a, false) :: cayleyPath (g * (ν a)⁻¹) w

end Published2.Graph
