/-
Chord diagrams on a family of strands.
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

/-!
# Chord diagrams on strands

The skeleton is a family of oriented intervals (strands) indexed by `ι`.  A chord joins two
distinct points of the skeleton; only the order of the end points along each strand matters.
We record a point as `(strand, height)`, the heights on a strand being `0, 1, 2, …` from the
start of the strand, so that two diagrams are the same exactly when they are equal as data.
-/

namespace StrandChord

/-- A chord diagram whose skeleton is a family of strands indexed by `ι`: finitely many chords,
each an unordered pair of points `(strand, height)`.  A chord has two distinct end points,
different chords share no end point, and the heights in use on a strand are `0, …, k - 1`.
The end points on one strand are ordered by height, the strand being oriented towards
increasing height.

See more: cdm-vassiliev-book p.310
Convention: the strands are indexed by any type with decidable equality, where the source has `n` vertical strands; a diagram is given up to the source's equivalence by the heights `0, 1, 2, …` of its end points along each strand; chords need not be horizontal. -/
structure Diagram (ι : Type*) [DecidableEq ι] where
  /-- The chords, as unordered pairs of points `(strand, height)`. -/
  chords : Finset (Sym2 (ι × ℕ))
  not_isDiag : ∀ c ∈ chords, ¬ c.IsDiag
  disjoint : ∀ c ∈ chords, ∀ c' ∈ chords, c ≠ c' → Disjoint c.toFinset c'.toFinset
  lower : ∀ c ∈ chords, ∀ x ∈ c.toFinset, ∀ h < x.2, ∃ c' ∈ chords, (x.1, h) ∈ c'

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- Two diagrams with the same chords are equal. -/
theorem ext_chords {D E : Diagram ι} (h : D.chords = E.chords) : D = E := by
  cases D
  cases E
  cases h
  rfl

instance decidableEq : DecidableEq (Diagram ι) := fun D E =>
  decidable_of_iff (D.chords = E.chords) ⟨ext_chords, fun h => h ▸ rfl⟩

/-- The degree (or order) of a chord diagram: its number of chords, which is half its number
of vertices.

See more: cdm-vassiliev-book p.155 -/
def degree (D : Diagram ι) : ℕ :=
  D.chords.card

end Diagram

end StrandChord
