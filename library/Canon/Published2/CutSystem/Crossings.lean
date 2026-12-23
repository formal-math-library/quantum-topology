/-
The number of crossings of two systems of curves.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Card

/-!
# Crossings of two cut systems

To join two cut systems of a surface by simple moves one makes their curves cross less and less
often.  The induction is over the number of points in which a curve of the one system crosses a
curve of the other.

## Main definition

* `Published2.CutSystem.crossings C D`: the number of crossings of the systems `C` and `D`.
-/

namespace Published2.CutSystem

/-- The **number of crossings** of two finite systems of curves `C i` and `D j` on a surface `S`:
the number of common points of `C i` and `D j`, summed over all pairs of a curve of the first system
and a curve of the second.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: the curves are subsets, and their actual common points are counted, without signs; the least value over isotopic systems is not taken; the number is `⊤` if two curves have infinitely many common points. -/
noncomputable def crossings {S ι κ : Type*} [Fintype ι] [Fintype κ] (C : ι → Set S)
    (D : κ → Set S) : ℕ∞ :=
  ∑ i, ∑ j, (C i ∩ D j).encard

end Published2.CutSystem
