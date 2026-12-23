/-
Circuit partitions of an oriented link diagram and their admissibility.
-/
import Canon.Diagram.Resolve
import Canon.Published3.Diagram.PartialState
import Mathlib.Data.List.Iterate

/-!
# Circuit partitions

Jaeger writes the HOMFLY-PT polynomial of a closed braid as a sum over sets of crossings.  The
crossings of a set are smoothed along the orientation and the others are kept.  The new diagram is
walked through from fixed starting points.  In Jaeger's sum a set counts when every smoothed
crossing is met for the first time on the strand that passed below there.  There is a second such
sum with the mirrored condition, in which it is the strand above; this is the condition defined
here.

## Main definitions

* `Published3.circuitPartition D o S`: the diagram with the crossings in `S` smoothed.
* `Published3.IsAdmissiblePartition D o l S`: this circuit partition is admissible for the starting
  points `l`.
-/

namespace Published3

open Diagram

/-- The **circuit partition** of the oriented link diagram `(D, o)` given by a set `S` of crossings:
every crossing in `S` is replaced by the smoothing that respects the directions of the strands, and
the other crossings stay as they are.

See more: ldh-homfly-polynomial-links p.15
Convention: for every oriented link diagram, where the source has closed braids. -/
def circuitPartition (D : PD) (o : D.Orientation) (S : Finset D.Crossing) : PartialState D :=
  fun c => if c ∈ S then some (D.orientedState o c) else none

/-- The passages through the crossings of `D`, smoothed ones included, in the order in which they
are met on running through the components of the state from the starting points in `l`, one after
the other.  A passage is recorded by the dart at which it arrives at the crossing; a component that
has been run through is not entered again. -/
def PartialState.passages {D : PD} (s : PartialState D) (l : List D.Dart) : List D.Dart :=
  (l.flatMap fun d =>
    List.iterate (fun a => D.edge (s.connect a)) (D.edge d) (Fintype.card D.Dart)).eraseDups

/-- The first of the two passages through the crossing `c`. -/
def PartialState.firstPassage {D : PD} (s : PartialState D) (l : List D.Dart) (c : D.Crossing) :
    Option D.Dart :=
  (s.passages l).find? fun a => a.1 = c

/-- The circuit partition given by the set `S` of crossings of the oriented link diagram `(D, o)` is
**admissible** for the list `l` of starting points.  A starting point lies on an arc, recorded by
the dart at which the arc leaves a crossing, and every component of the partition that meets a
crossing contains one.  On running from the starting points, in their order, through the components
of the partition, every crossing in `S` is reached for the first time on the strand of `D` that
passes over there.

For a closed braid on `n` strands, drawn downwards, the starting points are the `n` points at the
top, from left to right.  Then the first passage through a smoothed crossing runs on the right of
the second one where the crossing is positive, and on its left where it is negative.

See more: ldh-homfly-polynomial-links p.17
Convention: the second of the source's two conditions; the first one, Jaeger's, has the strand that passes below in place of the one above, and is this one for the mirror image; for every oriented link diagram and any starting points, where the source has closed braids. -/
def IsAdmissiblePartition (D : PD) (o : D.Orientation) (l : List D.Dart)
    (S : Finset D.Crossing) : Prop :=
  (∀ d ∈ l, o.out d = true) ∧
    (∀ d, (circuitPartition D o S).componentOf d ∈ l.map (circuitPartition D o S).componentOf) ∧
    ∀ c ∈ S, ∀ a ∈ (circuitPartition D o S).firstPassage l c, D.isOver a = true

instance (D : PD) (o : D.Orientation) (l : List D.Dart) (S : Finset D.Crossing) :
    Decidable (IsAdmissiblePartition D o l S) := by
  unfold IsAdmissiblePartition
  infer_instance

end Published3
