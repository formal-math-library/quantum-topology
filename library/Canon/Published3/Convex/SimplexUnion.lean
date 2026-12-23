import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Polyhedra of bounded size

## Main definition

* `Published3.IsPolyhedronOfSize d t X`: the set `X` is the union of at most `t` simplices of
  dimension `d`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set `X` is a compact **polyhedron made of at most `t` simplices** of dimension `d`: it is
the union of at most `t` sets, each of them the convex hull of `d + 1` points.

See more: standard textbooks
Convention: the simplices may meet in any way, and they may be flat, so that simplices of a smaller dimension are allowed; the empty set is the union of no simplex. -/
def IsPolyhedronOfSize (d t : ℕ) (X : Set E) : Prop :=
  ∃ S : Set (Set E), S.encard ≤ t ∧
    (∀ T ∈ S, ∃ v : Fin (d + 1) → E, T = convexHull ℝ (Set.range v)) ∧ X = ⋃₀ S

end Published3
