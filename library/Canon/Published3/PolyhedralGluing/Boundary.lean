import Canon.Lemmas.Links3.PolyhedralGluing.EdgeSides
import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Canon.Published3.Surface.FlagSurface

/-!
# The boundary of a gluing of polyhedra

The faces of the polyhedra that are not glued make up a closed surface, the boundary of the glued
manifold.

## Main definitions

* `Published3.PolyhedralGluing.boundary`: the boundary, as a surface given by flags.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The **other side in the boundary** on the same edge of the manifold.  An edge in the boundary
has two sides that are not glued; on the way from one to the other round the edge one passes through
all polyhedra at the edge. -/
noncomputable def boundaryMate (d : {d // G.glue d = d}) : {d // G.glue d = d} :=
  ⟨(G.existsUnique_ne_side d.2).choose, (G.existsUnique_ne_side d.2).choose_spec.1.2.1⟩

/-- The switches between the flags of the boundary: see `Published3.PolyhedralGluing.boundary`. -/
noncomputable def boundarySwitch :
    Fin 3 → {d // G.glue d = d} × Bool → {d // G.glue d = d} × Bool
  | 0, (d, b) => (d, !b)
  | 1, (d, true) => (⟨G.next d, by_contra fun h =>
      G.glue_ne_of_sameCycle (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)) h d.2⟩, false)
  | 1, (d, false) => (⟨G.next.symm d, by_contra fun h =>
      G.glue_ne_of_sameCycle ⟨1, by simp⟩ h d.2⟩, true)
  | 2, (d, b) => (G.boundaryMate d, !b)

private theorem boundaryMate_spec (d : {d // G.glue d = d}) : G.boundaryMate d ≠ d ∧
    ∃ s ∈ Subgroup.closure {G.flip, G.glue}, s d = (G.boundaryMate d : D) :=
  have h := (G.existsUnique_ne_side d.2).choose_spec.1
  ⟨fun e => h.1 (congrArg Subtype.val e), h.2.2⟩

private theorem boundaryMate_boundaryMate (d : {d // G.glue d = d}) :
    G.boundaryMate (G.boundaryMate d) = d := by
  obtain ⟨hne, s, hs, h⟩ := G.boundaryMate_spec d
  refine Subtype.ext ((G.existsUnique_ne_side (G.boundaryMate d).2).unique
    (G.existsUnique_ne_side (G.boundaryMate d).2).choose_spec.1 ⟨?_, d.2, s⁻¹, inv_mem hs, ?_⟩)
  · exact fun e => hne (Subtype.ext e.symm)
  · rw [← h]
    exact s.symm_apply_apply d

private theorem boundarySwitch_involutive : ∀ k, Function.Involutive (G.boundarySwitch k)
  | 0, (d, b) => by simp [boundarySwitch]
  | 1, (d, true) => by simp [boundarySwitch]
  | 1, (d, false) => by simp [boundarySwitch]
  | 2, (d, b) => by simp [boundarySwitch, boundaryMate_boundaryMate]

/-- The **boundary** of the manifold that is glued from polyhedra, as a closed surface.  It consists
of the faces that are not glued.  A flag of it is a side `d` of such a face together with one of its
two ends, the start `(d, false)` or the end `(d, true)`.

* `switch 0` passes to the other end of the side.
* `switch 1` passes to the other side of the face at this corner.
* `switch 2` passes to the other face in the boundary at the same edge of the manifold.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Kawarabayashi, Mohar, Nedela, Zeman, Automorphism groups of maps in linear time,
arXiv:2008.01616 (after Lienhardt, 1994))
Convention: where parts of the boundary meet in a vertex only, they are separated there. -/
noncomputable def boundary : FlagSurface ({d // G.glue d = d} × Bool) where
  switch k := (G.boundarySwitch_involutive k).toPerm
  switch_switch := G.boundarySwitch_involutive
  switch_comm _ := rfl
  switch_zero_ne := fun (d, b) => by simp [boundarySwitch]
  switch_one_ne := fun (d, b) => by cases b <;> simp [boundarySwitch]
  switch_two_ne := fun (d, b) h => (G.boundaryMate_spec d).1 (congrArg Prod.fst h)

end Published3.PolyhedralGluing
