/-
Noncrossing pairings of the arcs of a circle, with widths.
-/
import Canon.Published2.NoncrossingChords
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Noncrossing bands

Cut a circle into finitely many arcs and join them in pairs by bands across the disc that it bounds,
each as wide as the two arcs at its ends.  The bands can be drawn without crossings when the chords
between the arcs do not cross.

## Main definitions

* `Published2.NoncrossingBands L ι`: such arcs and bands on the circle of length `L`, with the arcs
  numbered by `ι`.
-/

namespace Published2

/-- A **noncrossing pairing with widths** of the circle of length `L`: the circle is cut into
finitely many arcs, numbered by `ι`; each arc has an opposite one of the same length, and the chords
that join opposite arcs do not cross.  Bands of these widths, one across the disc for each pair of
opposite arcs, are then disjoint.

See more: standard notion (Kreweras, Sur les partitions non croisées d'un cycle, for the pairings)
Convention: an arc contains the point at which it starts, going around the circle in the positive direction, and not the point at which it ends; crossings are read from the starting points. -/
structure NoncrossingBands (L : ℝ) [Fact (0 < L)] (ι : Type*) [Finite ι] where
  /-- The point at which an arc starts. -/
  start : ι → AddCircle L
  /-- The length of an arc. -/
  width : ι → ℝ
  /-- Arcs have positive length. -/
  width_pos : ∀ i, 0 < width i
  /-- Each point of the circle lies on exactly one arc. -/
  existsUnique_arc : ∀ x, ∃! i, ∃ t ∈ Set.Ico 0 (width i), start i + (t : ℝ) = x
  /-- The arc at the other end of the band. -/
  opposite : ι → ι
  /-- The opposite of the opposite arc is the arc itself. -/
  involutive : Function.Involutive opposite
  /-- No arc is its own opposite. -/
  opposite_ne : ∀ i, opposite i ≠ i
  /-- Opposite arcs have the same length. -/
  width_opposite : ∀ i, width (opposite i) = width i
  /-- The bands do not cross. -/
  isNoncrossing : NoncrossingChords.IsNoncrossing fun i => s(start i, start (opposite i))

end Published2
