import Canon.Diagram.PlaneMoves
import Mathlib.Order.RelSeries

/-!
# Sequences of Reidemeister moves

How many Reidemeister moves lead from one link diagram to another, and through how large diagrams.

## Main definitions

* `Published2.MoveSequence.JoinedWithin m D D'`: at most `m` moves turn `D` into `D'`.
* `Published2.MoveSequence.JoinedBelow B m D D'`: at most `m` moves turn `D` into `D'`, and no
  diagram on the way has more than `B` crossings. -/

open Diagram

namespace Published2.MoveSequence

variable {n : ℕ}

/-- The link diagram `D'` is obtained from `D` by a sequence of **at most `m` Reidemeister moves**.
Diagrams count as the same if an isotopy of the plane carries one onto the other.

See more: coward-lackenby-upper-bound p.1
Convention: the diagrams are directed, and moves and isotopies keep the directions. -/
def JoinedWithin (m : ℕ) (D D' : PlaneDiagram n) : Prop :=
  ∃ s : RelSeries {p : PlaneDiagram n × PlaneDiagram n | p.1.ReidemeisterStep p.2},
    s.length ≤ m ∧ s.head = D ∧ s.last.PlaneIsotopic D'

/-- The link diagram `D'` is obtained from `D` by a sequence of at most `m` Reidemeister moves in
which **every diagram has at most `B` crossings**.

See more: lackenby-polynomial-reidemeister p.1
Convention: the diagrams are directed, and moves and isotopies keep the directions. -/
def JoinedBelow (B m : ℕ) (D D' : PlaneDiagram n) : Prop :=
  ∃ s : RelSeries {p : PlaneDiagram n × PlaneDiagram n | p.1.ReidemeisterStep p.2},
    s.length ≤ m ∧ s.head = D ∧ s.last.PlaneIsotopic D' ∧ ∀ E ∈ s, E.crossingNumber ≤ B

end Published2.MoveSequence
