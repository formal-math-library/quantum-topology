/-
The path along an edge path of a graph.
-/
import Canon.Lemmas.Links2.Graph.Motion
import Mathlib.Topology.Path

/-!
# The path along an edge path

An edge path of a graph is a path in the geometric realization of the graph, which runs through the
edges one after the other with constant speed.

## Main definition

* `Published2.Graph.IsEdgePath.toPath`: the path along an edge path.
-/

namespace Published2.Graph

open Realization

variable {V L : Type*} {Γ : LinkGraph V L} {x y : V} {p : List L}

/-- The **path along an edge path** `p` from the vertex `x` to the vertex `y` of a graph, in the
geometric realization of the graph.  It runs through the edges of `p` one after the other at
constant speed: with `n` edges, along the edge number `i`, counted from `0`, in the time from
`i / n` to `(i + 1) / n`.  The path along the edge path of length zero rests at `x`.

See more: standard textbooks -/
noncomputable def IsEdgePath.toPath (h : IsEdgePath Γ x p y) : Path (vertex Γ x) (vertex Γ y) where
  toFun t := motion Γ x p (p.length * t)
  continuous_toFun := (continuous_motion h).comp (by fun_prop)
  source' := by simp [motion_zero h]
  target' := by simp [motion_length h]

end Published2.Graph
