/-
The medial map of a combinatorial map.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.CombinatorialMap.SameCycle
import Canon.Lemmas.Links3.CombinatorialMap.TwoSides

/-!
# The medial map

The medial graph of a graph on a surface has a vertex on each edge, and its edges run around the
faces from the middle of one side to the middle of the next, cutting the corners off. For a graph
given as a combinatorial map it is again a combinatorial map, on the same surface.

## Main definition

* `Published3.CombinatorialMap.medial M`: the medial map of the combinatorial map `M`.
-/

namespace Published3.CombinatorialMap

variable {D V E F : Type*} [Finite D]

/-- The **medial map** of a combinatorial map `M`: its vertices are the edges of `M`, its edges are
the corners of `M`, and it has one face for each vertex and one for each face of `M`.

The corner that `d` names lies between the dart `d` and the next dart at the same vertex, and the
medial edge that cuts it off joins the edges of these two darts. So a medial dart is a dart `d` of
`M` with a side: `(d, true)` starts on the edge of `d` and cuts off the corner on the left of `d`,
`(d, false)` the corner on the right. Anticlockwise around the edge of `d` the four medial darts are
`(d, true)`, `(d, false)`, `(flip d, true)` and `(flip d, false)`.

See more: ellis-monaghan-merino-tutte p.10
Convention: the source has connected plane graphs, here the map lies on any closed oriented surface, which need not be connected. -/
def medial (M : CombinatorialMapB D V E F) : CombinatorialMapB (D × Bool) E D (V ⊕ F) where
  rot :=
    { toFun
        | (d, true) => (d, false)
        | (d, false) => (M.flip d, true)
      invFun
        | (d, true) => (M.flip d, false)
        | (d, false) => (d, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp [M.flip_flip]
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp [M.flip_flip] }
  flip :=
    { toFun
        | (d, true) => (M.rot d, false)
        | (d, false) => (M.rot⁻¹ d, true)
      invFun
        | (d, true) => (M.rot d, false)
        | (d, false) => (M.rot⁻¹ d, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp }
  vert d := M.edge d.1
  edge
    | (d, true) => d
    | (d, false) => M.rot⁻¹ d
  face
    | (d, true) => .inl (M.vert d)
    | (d, false) => .inr (M.face (M.rot⁻¹ d))
  flip_flip := by rintro ⟨d, _ | _⟩ <;> simp
  flip_ne := by rintro ⟨d, _ | _⟩ <;> simp
  vert_surjective := fun e => (M.edge_surjective e).imp' (·, true) fun _ h => h
  edge_surjective := fun d => ⟨(d, true), rfl⟩
  face_surjective := by
    rintro (v | f)
    · exact (M.vert_surjective v).imp' (·, true) fun _ h => congrArg _ h
    · obtain ⟨d, rfl⟩ := M.face_surjective f
      exact ⟨(M.rot d, false), by simp⟩
  vert_eq_iff := by
    rintro ⟨x, b⟩ ⟨y, c⟩
    rw [M.edge_eq_iff]
    constructor
    · rintro (rfl | rfl)
      · cases b <;> cases c
        exacts [⟨0, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · cases b <;> cases c
        exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨2, rfl⟩]
    · refine fun h => (M.edge_eq_iff _ _).1
        (SameCycle.apply_eq_of_sameCycle (q := fun d : D × Bool => M.edge d.1) ?_ h)
      rintro ⟨d, _ | _⟩
      exacts [(M.edge_eq_iff _ _).2 (.inr (M.flip_flip d).symm), rfl]
  edge_eq_iff := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩
    · simp [eq_comm]
    · simp [eq_comm]
    · simpa using (Equiv.eq_symm_apply M.rot).trans eq_comm
    · simp [eq_comm]
  face_eq_iff := by
    rintro ⟨x, b⟩ ⟨y, c⟩
    rw [SameCycle.sameCycle_prod_iff
      (f := fun b => cond b M.rot (M.rot * (M.rot⁻¹ * M.flip) * M.rot⁻¹))]
    · cases b <;> cases c
      · change Sum.inr _ = Sum.inr _ ↔ _ ∧ Equiv.Perm.SameCycle (_ * _ * _) _ _
        rw [Equiv.Perm.sameCycle_conj, Sum.inr.injEq, M.face_eq_iff, and_iff_right rfl]
      all_goals simp [M.vert_eq_iff]
    · rintro x (_ | _)
      exacts [Prod.ext (M.rot.apply_symm_apply _).symm rfl, rfl]

end Published3.CombinatorialMap
