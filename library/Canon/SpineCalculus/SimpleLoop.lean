/-
Simple loops on the cusps of ideal triangulations.
-/
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Simple loops

A simple closed curve in normal position on a cusp is recorded, as a cyclic sequence of steps, by a
`CuspLoop`.  Conversely, such a sequence belongs to a simple closed curve when its steps can be
placed as disjoint arcs that close up to one curve, that is, when they are all the arcs of a
normal multicurve, each joined to the next.

## Main definitions

* `SpineCalculus.IsSimpleLoop`: loops recorded by simple closed curves in normal position.
-/

noncomputable section

namespace SpineCalculus

open Equiv TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The arc of the `i`-th step of a loop with position `p i`, counted from its corner. -/
abbrev stepArc (L : T.CuspLoop) (p : Fin (L.n + 1) → ℕ) (i : Fin (L.n + 1)) :
    T.Tet × Fin 4 × Fin 4 × ℕ :=
  ((L.step i).1, (L.step i).2 0, (L.step i).2 1, p i)

/-- A normal loop is **simple** if it runs once along a simple closed curve in normal position:
some oriented normal multicurve consists exactly of its steps, placed at positions `p` from their
corners, each turning to the same side as its step and meeting the next one at a crossing.

See more: ghrs-1-efficient-triangulations p.18
Convention: an arc is `true` where the step is an even ordering, as the two orientations are opposite; a simple curve round an end of an edge is simple too; meant for oriented ideal gluings, as gluings against the orientations of the numberings have no simple loops. -/
def IsSimpleLoop (L : T.CuspLoop) : Prop :=
  ∃ (γ : T.NormalMulticurve) (p : Fin (L.n + 1) → ℕ),
    Set.BijOn (stepArc L p) Set.univ {x | x.2.2.2 < (γ.arcs x.1 x.2.1 x.2.2.1).length} ∧
      ∀ i, (γ.arcs (L.step i).1 ((L.step i).2 0) ((L.step i).2 1))[p i]? =
          some (decide (Perm.sign (L.step i).2 = 1)) ∧
        (γ.ArcLink (stepArc L p i) (stepArc L p (i + 1)) ∨
          γ.ArcLink (stepArc L p (i + 1)) (stepArc L p i))

end SpineCalculus

end
