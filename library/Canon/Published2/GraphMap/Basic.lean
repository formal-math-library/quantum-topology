import Canon.Published2.GraphMap.EdgePath

/-!
# Maps of graphs

A map of graphs, in the sense in which self-maps of graphs represent automorphisms of free groups
and mapping classes of surfaces, takes vertices to vertices and runs along each edge over an edge
path.  Up to the speed on the edges it is given by the images of the vertices and by these paths.

## Main definitions

* `Published2.GraphMap Γ Δ`: maps from the graph `Γ` to the graph `Δ`.
* `Published2.GraphMap.mapPath f p`: the image under `f` of the edge path `p`.
-/

namespace Published2

variable {V L W K : Type*}

/-- A map from the graph `Γ` to the graph `Δ`: it takes each vertex of `Γ` to a vertex of `Δ` and
each oriented edge of `Γ` to an edge path of `Δ` that leads from the image of the start of the edge
to the image of its end, and it takes the reverse of an edge to the inverse of the path.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739,
Definition 2.1 (after Bestvina and Handel, 1992); Kapovich and Pfaff, A train track directed random
walk on Out(F_r), arXiv:1409.8044, Definition 2.4
Convention: maps are taken up to the speed at which they run along the edges; the path of an edge may have length zero, in which case the edge is mapped to a vertex, and it may backtrack. -/
@[ext]
structure GraphMap (Γ : LinkGraph V L) (Δ : LinkGraph W K) where
  /-- The image of a vertex. -/
  onVertex : V → W
  /-- The edge path over which an oriented edge runs. -/
  onEdge : L → List K
  isEdgePath_onEdge : ∀ e,
    Graph.IsEdgePath Δ (onVertex (Γ.source e)) (onEdge e) (onVertex (Γ.target e))
  onEdge_reverse : ∀ e, onEdge (Γ.reverse e) = Graph.inverse Δ (onEdge e)

/-- The image of an edge path under a map of graphs: the images of its edges, one after the other.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739,
Definition 2.1 (after Bestvina and Handel, 1992); Kapovich and Pfaff, A train track directed random
walk on Out(F_r), arXiv:1409.8044, Definition 2.4 -/
def GraphMap.mapPath {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ) (p : List L) :
    List K :=
  p.flatMap f.onEdge

end Published2
