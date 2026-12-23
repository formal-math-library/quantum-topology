import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.GraphMap.Basic

/-!
# Sliding the image of a vertex

A map of graphs can be changed by a homotopy that moves the image of one vertex along an edge.  If
the images of all edges at the vertex begin with that edge, they become shorter.  The vertex may
also be a point of the subdivision along the map (`Published2.GraphMap.subdivision`) at which the
map backtracks.

## Main definitions

* `Published2.GraphMap.slideVertex f v h`: the image of the vertex `v` under the map `f` slides
  along `h`.

## See more

* M. Bestvina, M. Handel, *Train-tracks for surface homeomorphisms*
* M. Bestvina, M. Feighn, M. Handel, *The Tits alternative for Out(Fₙ) I*
-/

namespace Published2.GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

private theorem isEdgePath_tail {x y : W} {p : List K} {h : K} (hp : Graph.IsEdgePath Δ x p y)
    (hh : p.head? = some h) : Graph.IsEdgePath Δ (Δ.target h) p.tail y := by
  cases p with
  | nil => simp at hh
  | cons e p =>
    obtain rfl : e = h := by simpa using hh
    exact hp.2

private theorem isEdgePath_dropLast {x y : W} {p : List K} {h : K} (hp : Graph.IsEdgePath Δ x p y)
    (hh : p.getLast? = some (Δ.reverse h)) : Graph.IsEdgePath Δ x p.dropLast (Δ.target h) := by
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hh
  obtain ⟨z, hq, hz⟩ := (Graph.isEdgePath_append Δ).1 hp
  rw [List.dropLast_concat]
  obtain rfl : Δ.source (Δ.reverse h) = z := hz.1
  rwa [Graph.source_reverse] at hq

private theorem inverse_tail (p : List K) :
    Graph.inverse Δ p.tail = (Graph.inverse Δ p).dropLast := by
  simp [Graph.inverse, List.dropLast_reverse]

private theorem inverse_dropLast (p : List K) :
    Graph.inverse Δ p.dropLast = (Graph.inverse Δ p).tail := by
  simp [Graph.inverse, List.tail_reverse]

private theorem getLast?_onEdge {f : GraphMap Γ Δ} {v : V} {h : K}
    (hf : ∀ e, Γ.source e = v → (f.onEdge e).head? = some h) {e : L} (he : Γ.target e = v) :
    (f.onEdge e).getLast? = some (Δ.reverse h) := by
  have h1 := hf (Γ.reverse e) ((Graph.source_reverse Γ e).trans he)
  rw [f.onEdge_reverse, Graph.inverse, List.head?_reverse, List.getLast?_map] at h1
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h1
  rw [hk, Δ.reverse_reverse]

private theorem getLast?_tail {p : List K} {h : K} (h1 : p.head? = some h)
    (h2 : p.getLast? = some (Δ.reverse h)) : p.tail.getLast? = some (Δ.reverse h) := by
  match p with
  | [] => simp at h1
  | [e] =>
    obtain rfl : e = h := by simpa using h1
    exact absurd (by simpa using h2) (Δ.reverse_ne e).symm
  | _ :: _ :: _ => simpa using h2

open Classical in
/-- The map of graphs that is obtained from `f` by **sliding** the image of the vertex `v` along
the oriented edge `h`, when the paths over which `f` runs along the edges that start at `v` all
begin with `h`.  The new map takes `v` to the end of `h`, and `h` is left out at the beginning of
those paths, and at the end of the paths of the reversed edges.

See more: standard textbooks -/
noncomputable def slideVertex (f : GraphMap Γ Δ) (v : V) (h : K) (hf : Δ.source h = f.onVertex v ∧
    ∀ e, Γ.source e = v → (f.onEdge e).head? = some h) : GraphMap Γ Δ where
  onVertex x := if x = v then Δ.target h else f.onVertex x
  onEdge e := if Γ.source e = v then
      if Γ.target e = v then (f.onEdge e).tail.dropLast else (f.onEdge e).tail
    else if Γ.target e = v then (f.onEdge e).dropLast else f.onEdge e
  isEdgePath_onEdge e := by
    have he := f.isEdgePath_onEdge e
    split_ifs with h1 h2 h2
    · exact isEdgePath_dropLast (isEdgePath_tail he (hf.2 e h1))
        (getLast?_tail (hf.2 e h1) (getLast?_onEdge hf.2 h2))
    · exact isEdgePath_tail he (hf.2 e h1)
    · exact isEdgePath_dropLast he (getLast?_onEdge hf.2 h2)
    · exact he
  onEdge_reverse e := by
    rw [Graph.source_reverse, Graph.target_reverse, f.onEdge_reverse]
    split_ifs
    · rw [inverse_dropLast, inverse_tail, List.tail_dropLast]
    · rw [inverse_dropLast]
    · rw [inverse_tail]
    · rfl

end Published2.GraphMap
