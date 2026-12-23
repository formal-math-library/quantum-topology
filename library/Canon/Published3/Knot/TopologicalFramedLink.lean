/-
Framed links in the topological category, given by disjoint open solid tori.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Topological framed links

A framed link can be given by disjoint solid tori around its components: the link consists of their
cores, and each component is framed by a parallel on the boundary of its solid torus.  In the
topological category, where a knot need not have a solid torus around it, this is the definition.
For smooth links see `Knot.Tube`.

## Main definition

* `Published3.IsTopologicalFramedLink ν`: the maps `ν i` are disjoint open solid tori.
-/

namespace Published3

/-- The maps `ν i` of `S¹ × ℝ²` to the space `M` form a **topological framed link** with `n`
components: they are homeomorphisms onto disjoint open subsets of `M`.  The `i`-th component of the
link is `ν i (S¹ × {0})`, and it is framed by the parallel `ν i (S¹ × {1})`.

See more: purcell-hyperbolic-knot-theory p.14
Original citation: Kirby, The Topology of 4-Manifolds.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, 19.4.1; Purcell,
Hyperbolic Knot Theory, arXiv:2002.12652, Exercise 7.5)
Convention: any number of components, in any space, with homeomorphisms onto open sets in place of the smooth or PL embeddings of one solid torus in the 3-sphere (Purcell); the plane is `ℂ`, and over its closed unit disc lie the solid tori `S¹ × D²` of the sources. -/
structure IsTopologicalFramedLink {M : Type*} [TopologicalSpace M] {n : ℕ}
    (ν : Fin n → Circle × ℂ → M) : Prop where
  /-- Each map is a homeomorphism onto an open set. -/
  isOpenEmbedding (i : Fin n) : Topology.IsOpenEmbedding (ν i)
  /-- The solid tori are disjoint. -/
  disjoint_range (i j : Fin n) : i ≠ j → Disjoint (Set.range (ν i)) (Set.range (ν j))

end Published3
