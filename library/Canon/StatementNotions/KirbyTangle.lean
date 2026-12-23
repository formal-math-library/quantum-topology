/-
Kirby tangles in a box, with their dotted unknots.
-/
import Canon.Tangle.Framed
import Canon.Tangle.Product
import Mathlib.Analysis.Complex.Basic

/-!
# Kirby tangles

A Kirby tangle consists of an undotted framed tangle and of dotted unknots, which span disjoint
disks.  It leads from the ends on the bottom of its box to the ends on the top.

## Main definitions

* `StatementNotions.AreSpanningDisks T Δ`: disks that a tangle crosses transversally.
* `StatementNotions.KirbyTangle a c m`: Kirby tangles with `a` arcs, `c` undotted closed components
  and `m` dotted unknots.
-/

open Metric Set TangleB
open scoped ContDiff

namespace StatementNotions

/-- The maps `Δ i` are smooth embeddings of the closed unit disk into the open box of the tangle
`T`, with disjoint images.  The tangle misses the boundary circles of these disks and crosses their
interiors transversally. -/
def AreSpanningDisks {a c m : ℕ} (T : TangleB a c) (Δ : Fin m → ℂ → ℝ × ℝ × ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (Δ i)) ∧
    (∀ i j, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      Δ i w = Δ j w' → i = j ∧ w = w') ∧
    (∀ i, ∀ w ∈ closedBall (0 : ℂ) 1,
      Function.Injective (fderiv ℝ (Δ i) w) ∧ Δ i w ∈ openBox T.width T.height) ∧
    ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ v, (Δ i w, v) ∈ T.orientedCarrier →
      ‖w‖ < 1 ∧ v ∉ range (fderiv ℝ (Δ i) w)

/-- A **Kirby tangle** in a box, from a set `source` of `k` points on the bottom to a set `target`
of `l` points on the top: an undotted tangle, which consists of `a = (k + l) / 2` arcs with end
points in these two sets and of `c` closed components, all with the blackboard framing, and `m`
dotted unknots, which bound disjoint disks in the open box.  The undotted tangle is transversal to
the disks.

See more: bbrp-algebraic-presentation-4 p.32
Convention: a flat disk is the image of the flat unit disk under a smooth embedding, and a dotted unknot is the boundary of its disk; the box has any width and height, the ends may lie anywhere on the middle lines of its bottom and top, and the components and the disks are parametrised. -/
structure KirbyTangle (a c m : ℕ) extends FramedTangleB a c where
  /-- The `k` ends on the middle line of the bottom, given by their first coordinates. -/
  source : Finset ℝ
  /-- The `l` ends on the middle line of the top, given by their first coordinates. -/
  target : Finset ℝ
  /-- The disk spanned by the `i`-th dotted unknot, as a map of the closed unit disk. -/
  disk : Fin m → ℂ → ℝ × ℝ × ℝ
  card_source_add_card_target : source.card + target.card = 2 * a
  arc_end_mem : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
    (∃ x ∈ source, arc i t = (x, 0, 0)) ∨ ∃ x ∈ target, arc i t = (x, 0, height)
  isBlackboard : toFramedTangleB.IsBlackboard
  areSpanningDisks : AreSpanningDisks toTangleB disk

end StatementNotions
