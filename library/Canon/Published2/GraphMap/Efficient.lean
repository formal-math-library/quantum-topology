import Canon.Published2.GraphMap.Basic

/-!
# Efficient maps of graphs

Automorphisms of free groups and mapping classes of surfaces with punctures are given by maps of a
graph to itself.  Such a map is efficient if none of its powers backtracks.

## Main definitions

* `Published2.GraphMap.IsEfficient f`: no power of the map `f` backtracks inside an edge.

## See more

* M. Bestvina, M. Handel, *Train tracks and automorphisms of free groups*
* M. Bestvina, M. Handel, *Train-tracks for surface homeomorphisms*
-/

namespace Published2.GraphMap

variable {V L : Type*} {Γ : LinkGraph V L}

/-- The map `f` of a graph to itself is efficient, or a train track map: no power of `f` backtracks
inside an edge.  The path over which the power `f ^ n` runs along an oriented edge `e` is the image
of the path `e` under `n` applications of `f`; it has to be reduced.

See more: standard notion (M. Bestvina, M. Handel, Train-tracks for surface homeomorphisms, Topology 34 (1995))
Convention: powers of `f` may take edges to vertices. -/
def IsEfficient (f : GraphMap Γ Γ) : Prop :=
  ∀ (n : ℕ) (e : L), Graph.IsReduced Γ (f.mapPath^[n] [e])

end Published2.GraphMap
