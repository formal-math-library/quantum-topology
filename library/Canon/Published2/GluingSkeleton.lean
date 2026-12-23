/-
The 1-skeleton of a triangulation by glued tetrahedra, as a graph.
-/
import Canon.Lemmas.Links2.EdgeDegree
import Mathlib.Combinatorics.Graph.Basic

/-!
# The 1-skeleton of a gluing of tetrahedra

The vertices and edges of a triangulation form a graph.  When the triangulation comes from gluing
tetrahedra along their faces, several edges can join the same two vertices, and an edge can be a
loop: in the triangulation of the complement of the figure-eight knot by two tetrahedra both edges
are loops at the only vertex.

## Main definitions

* `Published2.GluingSkeleton.skeleton`: the graph of the vertices and edges of the glued space.
-/

namespace Published2.GluingSkeleton

open EdgeDegree

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

variable {g} in
/-- Faces that a chain of pairings connects have the same vertices in the glued space. -/
theorem image_vertex_eq {x y : τ × Finset (Fin 4)} (h : Relation.EqvGen (FaceGlued g) x y) :
    g.vertex x.1 '' x.2 = g.vertex y.1 '' y.2 := by
  induction h with
  | rel x y h =>
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain ⟨a, ha, h1, h2⟩ := h
    subst h1 h2
    rw [Finset.coe_map, Set.image_image]
    refine Set.image_congr fun c hc => Quot.sound ⟨a, ?_, rfl, fun d => ?_⟩
    · exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hc ha).symm _
    · simp [Pi.single_apply]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The 1-skeleton of the triangulation that a gluing of tetrahedra gives, as a graph with loops and
multiple edges.  Its vertices are the vertices of the tetrahedra, as points of the glued space, and
its edges are the edges of the tetrahedra, as closed subsets of this space.

See more: ghrs-1-efficient-triangulations p.20
Convention: any gluing of tetrahedra is allowed; in the source all its vertices are cusps. -/
def skeleton : Graph g.space (Set g.space) where
  vertexSet := {v | ∃ t a, g.vertex t a = v}
  IsLink e x y := ∃ t a b, a ≠ b ∧ simplex g t {a, b} = e ∧ g.vertex t a = x ∧ g.vertex t b = y
  isLink_symm e _ := ⟨fun x y ⟨t, a, b, hab, he, hx, hy⟩ =>
    ⟨t, b, a, hab.symm, by rw [Finset.pair_comm, he], hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨t, a, b, -, rfl, rfl, rfl⟩ ⟨t', a', b', -, he, rfl, rfl⟩
    have h := image_vertex_eq ((simplex_eq_simplex_iff (x := (t', {a', b'})) (y := (t, {a, b}))
      (by simp) (by simp)).1 he)
    have h1 : g.vertex t a ∈ g.vertex t' '' ({a', b'} : Finset (Fin 4)) := h ▸ ⟨a, by simp, rfl⟩
    simpa [eq_comm] using h1
  left_mem_of_isLink := fun _ _ _ ⟨t, a, _, _, _, h, _⟩ => ⟨t, a, h⟩

end Published2.GluingSkeleton
