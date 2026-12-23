/-
Polygons: discs with marked points on the boundary.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Polygons

An `n`-gon is a disc with `n` marked points on its boundary circle, the vertices.  The polygons in
a surface, which are maps of a regular polygon, are the `P`-`n`-gons of
`Skein.PointedSurface.IsPPolygon`.

## Main definitions

* `Published2.MarkedSurface.IsPolygon M n`: the space with the set `M` of marked points is an
  `n`-gon.
-/

open Metric

namespace Published2.MarkedSurface

/-- The space `S` with the finite set `M` of marked points is an **`n`-gon**: it is a closed disc
with `n` marked points, all of them on the boundary circle.

See more: fomin-shapiro-thurston-triangulated-surfaces p.5 -/
def IsPolygon {S : Type*} [TopologicalSpace S] (M : Finset S) (n : ℕ) : Prop :=
  M.card = n ∧ ∃ e : S ≃ₜ closedBall (0 : ℂ) 1, ∀ p ∈ M, ‖(e p : ℂ)‖ = 1

end Published2.MarkedSurface
