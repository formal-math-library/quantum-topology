import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Published3.Surface.FlagSurfaceBoundary

/-!
# Vertex links in a gluing of polyhedra

Cut off all corners of the polyhedra of a gluing.  The polygons that appear at the cuts are glued
along their sides, as the faces of the polyhedra are.  They make up one surface round every vertex
of the glued space, the link of this vertex.

## Main definitions

* `Published3.PolyhedralGluing.links`: the links of all vertices, as one surface.
* `Published3.PolyhedralGluing.HasDiscLinks`: every link is a disc.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D]

open scoped Classical in
/-- The switches between the flags of the links: see `Published3.PolyhedralGluing.links`. -/
noncomputable def linkSwitch (G : PolyhedralGluing D) : Fin 3 → D × Bool → D × Bool
  | 0, (d, true) => (G.next d, false)
  | 0, (d, false) => (G.next.symm d, true)
  | 1, (d, b) => (G.flip d, !b)
  | 2, (d, b) => if G.glue d = d then (d, b) else (G.glue d, !b)

private theorem linkSwitch_involutive (G : PolyhedralGluing D) :
    ∀ k, Function.Involutive (G.linkSwitch k)
  | 0, (d, true) => by simp [linkSwitch]
  | 0, (d, false) => by simp [linkSwitch]
  | 1, (d, b) => by simp [linkSwitch, G.flip_flip]
  | 2, (d, b) => by
    by_cases h : G.glue d = d
    · simp [linkSwitch, h]
    · simp [linkSwitch, h, G.glue_glue, Ne.symm h]

/-- The **links of the vertices** in a gluing of polyhedra, as one surface, whose components are the
links of the single vertices.

A polygon of the links cuts off a corner of a polyhedron.  It has a side in every face and a corner
on every edge that it meets.  So a flag of the links is a side `d` of a face together with one of
its two ends, the start `(d, false)` or the end `(d, true)`.

* `switch 0` passes to the other side of the face at the same corner of the face.
* `switch 1` passes to the other face at the same edge.
* `switch 2` passes to the side to which `d` is glued, if there is one.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi
Diagrams and Delaunay Triangulations, arXiv:0805.0292, Definition 6.4 and the paragraph on singular
vertices after it) -/
noncomputable def links (G : PolyhedralGluing D) : FlagSurface (D × Bool) where
  switch k := (G.linkSwitch_involutive k).toPerm
  switch_switch := G.linkSwitch_involutive
  switch_comm := fun (d, b) => by
    have hnext : G.next.SameCycle d (G.next d) := ⟨1, by simp⟩
    have hprev : G.next.SameCycle d (G.next.symm d) := ⟨-1, by simp⟩
    by_cases h : G.glue d = d
    · have h₁ : G.glue (G.next d) = G.next d :=
        by_contra fun h₁ => G.glue_ne_of_sameCycle hnext.symm h₁ h
      have h₂ : G.glue (G.next.symm d) = G.next.symm d :=
        by_contra fun h₂ => G.glue_ne_of_sameCycle hprev.symm h₂ h
      cases b <;> simp [linkSwitch, h, h₁, h₂]
    · have h₁ := G.glue_ne_of_sameCycle hnext h
      have h₂ := G.glue_ne_of_sameCycle hprev h
      cases b
      · simp [linkSwitch, h, h₂, G.next_glue h]
      · simp [linkSwitch, h, h₁, Equiv.symm_apply_eq, G.next_glue_next d h]
  switch_zero_ne := fun (d, b) => by cases b <;> simp [linkSwitch]
  switch_one_ne := fun (d, b) => by simp [linkSwitch]
  switch_two_ne := fun (d, b) he => by
    by_cases h : G.glue d = d
    · cases b <;> simp [linkSwitch, h] at he
    · refine G.not_sameCycle_glue d h ?_
      cases b
      · exact ⟨-1, by simpa [linkSwitch, h, eq_comm] using he⟩
      · exact ⟨1, by simpa [linkSwitch, h, eq_comm] using he⟩

/-- The gluing of polyhedra **has disc links**: the link of every vertex is a disc.  So the glued
space is a manifold at every vertex, and every vertex lies on its boundary.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi
Diagrams and Delaunay Triangulations, arXiv:0805.0292, Definition 6.4 and the paragraph on singular
vertices after it) -/
def HasDiscLinks (G : PolyhedralGluing D) : Prop :=
  ∀ x, (G.links.restrict (G.links.component x) fun _ _ =>
    FlagSurface.switch_mem_component_iff).IsDisc

end Published3.PolyhedralGluing
