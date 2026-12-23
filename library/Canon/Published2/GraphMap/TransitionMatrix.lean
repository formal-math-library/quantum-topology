import Canon.Published2.GraphMap.Basic
import Canon.Published2.GraphMap.Edge
import Mathlib.Data.Matrix.Basic

/-!
# The transition matrix of a map of graphs

The transition matrix of a map of graphs counts how often the images of the edges of the one graph
run over the edges of the other, in either direction.

## Main definitions

* `Published2.GraphMap.transitionMatrix f`: the transition matrix of `f`.
-/

namespace Published2.GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

open Classical in
/-- The transition matrix of a map `f` of graphs: its entry for an edge `a` of the target and an
edge `b` of the source is the number of times that the image of `b` runs over `a`, in either
direction.

See more: Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739, Section
2.4, after Remark 2.8 (after Bestvina and Handel, 1992)
Convention: the columns belong to the edges that are mapped and the rows to the edges that are crossed, so that the matrix of a composite is the product of the matrices; the two graphs may differ. -/
noncomputable def transitionMatrix (f : GraphMap Γ Δ) : Matrix (Graph.Edge Δ) (Graph.Edge Γ) ℕ :=
  Matrix.of fun a => Quot.lift (fun e => (f.onEdge e).countP fun k => Graph.edge Δ k = a)
    fun e e' h => by
      have hk : ∀ k, Graph.edge Δ (Δ.reverse k) = Graph.edge Δ k := fun k =>
        (Quot.sound (r := fun e e' => e' = Δ.reverse e) rfl).symm
      simp only [h, f.onEdge_reverse, Graph.inverse, List.countP_reverse, List.countP_map,
        Function.comp_def, hk]

end Published2.GraphMap
