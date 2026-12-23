/-
Cutting a surface given by flags along some of its edges.
-/
import Canon.Lemmas.Links3.Surface.FlagSurface

/-!
# Cutting a surface along a graph

A surface that is glued from polygons can be cut open along some of its edges: the sides on these
edges are not glued any more.

## Main definitions

* `Published3.FlagSurface.cutAlong`: the surface cut along a set of edges.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

open scoped Classical in
/-- The switches between the flags of a surface that is cut open: see
`Published3.FlagSurface.cutAlong`. -/
noncomputable def cutSwitch (S : FlagSurface Φ) (E : Set (S.Cell 1)) (k : Fin 3) (x : Φ) : Φ :=
  if k = 2 ∧ S.cellOf 1 x ∈ E then x else S.switch k x

private theorem cutSwitch_involutive (S : FlagSurface Φ) (E : Set (S.Cell 1)) (k : Fin 3) :
    Function.Involutive (S.cutSwitch E k) := fun x => by
  by_cases h : k = 2 ∧ S.cellOf 1 x ∈ E
  · simp [cutSwitch, h]
  · have h' : ¬(k = 2 ∧ S.cellOf 1 (S.switch k x) ∈ E) := by
      rintro ⟨rfl, h'⟩
      exact h ⟨rfl, by rwa [cellOf_switch (by decide)] at h'⟩
    simp only [cutSwitch, h, h', if_false, S.switch_switch]

/-- The surface given by flags **cut along the edges** in `E`: the sides on these edges are not
glued any more.  An edge in `E` that is not on the boundary of the surface leaves two edges on the
boundary of the new one.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.2, Glossary: Cutting) -/
noncomputable def cutAlong (S : FlagSurface Φ) (E : Set (S.Cell 1)) : FlagSurface Φ where
  switch k := (S.cutSwitch_involutive E k).toPerm
  switch_switch := S.cutSwitch_involutive E
  switch_comm x := by
    by_cases h : S.cellOf 1 x ∈ E <;>
      simp [cutSwitch, h, cellOf_switch (S := S) (show (0 : Fin 3) ≠ 1 by decide), S.switch_comm]
  switch_zero_ne x := by simpa [cutSwitch] using S.switch_zero_ne x
  switch_one_ne x := by simpa [cutSwitch] using S.switch_one_ne x
  switch_two_ne x := by
    by_cases h : S.cellOf 1 x ∈ E
    · simpa [cutSwitch, h] using (S.switch_zero_ne x).symm
    · simpa [cutSwitch, h] using S.switch_two_ne x

end Published3.FlagSurface
