/-
The continuous map of a map of graphs.
-/
import Canon.Lemmas.Links2.Graph.MotionInverse
import Canon.Published2.GraphMap.Basic

/-!
# The continuous map of a map of graphs

A map of graphs is given by the images of the vertices and by the edge paths over which the edges
run. It is a continuous map of the geometric realizations once the speed on the edges is chosen.

## Main definition

* `Published2.GraphMap.realize f`: the continuous map that runs along every edge at constant speed.
-/

namespace Published2.GraphMap

open Graph Realization

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- The **continuous map of a map of graphs**, between the geometric realizations of the graphs.  It
takes every vertex to its image, and it runs along every edge at constant speed through the edge
path of this edge. An edge whose edge path has length zero is mapped to a vertex.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739,
Definitions 2.1 and 2.4 (after Bestvina and Handel, 1992); Druţu and Kapovich, Geometric Group
Theory, Definition 1.39
Convention: the speed is such that all edges of the edge path of one edge take the same time. -/
noncomputable def realize (f : GraphMap Γ Δ) : C(Realization Γ, Realization Δ) :=
  Realization.lift (fun v => vertex Δ (f.onVertex v)) (fun e => (f.isEdgePath_onEdge e).toPath)
    (fun e => (f.isEdgePath_onEdge e).toPath.source)
    (fun e => (f.isEdgePath_onEdge e).toPath_symm_apply _ (congrArg f.onVertex (source_reverse Γ e))
      (f.onEdge_reverse e))
    fun e => (f.isEdgePath_onEdge e).toPath.continuous

end Published2.GraphMap
