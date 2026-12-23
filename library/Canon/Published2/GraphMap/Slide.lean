/-
Sliding the ends of edges of a graph along an edge path.
-/
import Canon.Lemmas.Links2.Graph.GraphMap

/-!
# Slides

In a slide the ends of some edges of a graph, which lie at one vertex, are moved along an edge path
to the end of the path.  The new graph is homotopy equivalent to the old one, and a map of the old
graph to itself becomes a map of the new one.

## Main definitions

* `Published2.GraphSlide.IsSlide Γ Δ S x α y`: `Δ` comes from `Γ` by a slide along `α`.
* `Published2.GraphSlide.IsSlide.equivalence`: the homotopy equivalence from `Γ` to `Δ`.
* `Published2.GraphSlide.IsSlide.conjugate`: a map of `Γ` to itself after the slide.
-/

noncomputable section

namespace Published2.GraphSlide

open Graph

variable {V L : Type*} {Γ Δ : LinkGraph V L} {S : Set L} {x y : V} {α : List L}

/-- The graph `Δ` comes from the graph `Γ` by **sliding** the oriented edges in `S`, which end at
`x`, along the edge path `α` from `x` to `y`: in `Δ` they end at `y`, and every other end of an edge
is where it was. The path contains no edge that slides, in either direction.

See more: standard notion (Bestvina, Feighn and Handel, The Tits alternative for Out(F_n) I, sliding)
Convention: the edges keep their names; several edges may slide together, and both ends of an edge may slide. -/
structure IsSlide (Γ Δ : LinkGraph V L) (S : Set L) (x : V) (α : List L) (y : V) : Prop where
  /-- The edges are reversed as before. -/
  reverse_eq (e : L) : Δ.reverse e = Γ.reverse e
  /-- The sliding edges end at the start of the path. -/
  target_eq_start (e : L) (he : e ∈ S) : Γ.target e = x
  /-- They are moved to the end of the path. -/
  target_eq_end (e : L) (he : e ∈ S) : Δ.target e = y
  /-- The other ends do not move. -/
  target_eq (e : L) (he : e ∉ S) : Δ.target e = Γ.target e
  /-- The edges slide along an edge path. -/
  isEdgePath : IsEdgePath Γ x α y
  /-- The edges of the path do not slide. -/
  notMem (e : L) (he : e ∈ α) : e ∉ S ∧ Γ.reverse e ∉ S

/-- An edge path of edges that do not slide is an edge path of the new graph. -/
private theorem IsSlide.isEdgePath_of_forall (h : IsSlide Γ Δ S x α y) {β : List L} {v w : V}
    (hβ : ∀ e ∈ β, e ∉ S ∧ Γ.reverse e ∉ S) (hp : IsEdgePath Γ v β w) : IsEdgePath Δ v β w := by
  induction β generalizing v with
  | nil => exact hp
  | cons e β ih =>
    have he := hβ e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [LinkGraph.source, h.reverse_eq, h.target_eq _ he.2]
      exact hp.1
    · rw [h.target_eq _ he.1]
      exact ih (fun e he => hβ e (List.mem_cons_of_mem _ he)) hp.2

/-- The slide can be undone by a slide along the inverse path. -/
theorem IsSlide.symm (h : IsSlide Γ Δ S x α y) : IsSlide Δ Γ S y (inverse Γ α) x where
  reverse_eq e := (h.reverse_eq e).symm
  target_eq_start := h.target_eq_end
  target_eq_end := h.target_eq_start
  target_eq e he := (h.target_eq e he).symm
  isEdgePath := by
    refine h.isEdgePath_of_forall (fun e he => ?_) (h.isEdgePath.inverse Γ)
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    rw [Γ.reverse_reverse]
    exact (h.notMem e' he').symm
  notMem e he := by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    rw [h.reverse_eq, Γ.reverse_reverse]
    exact (h.notMem e' he').symm

open Classical in
/-- The **homotopy equivalence from a graph to its slide**: a sliding edge is sent to the slid edge
followed by the path `α` backwards, and an edge that does not slide is sent to itself.

See more: standard notion (Bestvina, Feighn and Handel, The Tits alternative for Out(F_n) I, sliding)
Convention: the reverse of a sliding edge is sent to `α` followed by the reverse of the slid edge, and an edge that slides at both ends has `α` in front and `α` backwards behind. -/
def IsSlide.equivalence (h : IsSlide Γ Δ S x α y) : GraphMap Γ Δ where
  onVertex v := v
  onEdge e := (if Γ.reverse e ∈ S then α else []) ++ e :: if e ∈ S then inverse Γ α else []
  isEdgePath_onEdge e := by
    have hα : IsEdgePath Δ x α y := h.isEdgePath_of_forall h.notMem h.isEdgePath
    rw [isEdgePath_append]
    refine ⟨Δ.source e, ?_, rfl, ?_⟩
    · rw [LinkGraph.source, LinkGraph.source, h.reverse_eq]
      split_ifs with hr
      · rwa [h.target_eq_start _ hr, h.target_eq_end _ hr]
      · exact (h.target_eq _ hr).symm
    · split_ifs with he
      · rw [h.target_eq_start _ he, h.target_eq_end _ he]
        exact h.symm.isEdgePath
      · exact h.target_eq _ he
  onEdge_reverse e := by
    have hr : inverse Δ = inverse Γ := by
      funext p
      rw [inverse, inverse, funext h.reverse_eq]
    rw [hr, inverse_append, inverse_cons, Γ.reverse_reverse]
    split_ifs <;> simp [inverse_inverse, show inverse Γ [] = [] from rfl]

/-- A map of a graph to itself **after a slide**: the slide is undone, the map is applied, and the
edges slide again.

See more: standard notion (Bestvina, Feighn and Handel, The Tits alternative for Out(F_n) I, sliding)
Convention: the images of the edges may backtrack; the source removes the backtracking afterwards. -/
def IsSlide.conjugate (h : IsSlide Γ Δ S x α y) (f : GraphMap Γ Γ) : GraphMap Δ Δ :=
  h.equivalence.comp (f.comp h.symm.equivalence)

end Published2.GraphSlide

end
