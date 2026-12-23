/-
The reduction of the cusps on a loop of an oriented state.
-/
import Mathlib.Data.List.Rotate

/-!
# Reduction of cusps on a loop

A loop of an oriented state carries cusps, each lying on one of the two sides of the loop.  Read
along the loop they form a cyclic word in two letters.  Two cusps next to each other on the same
side cancel.  The number of cusps that remain is twice the arrow number of the loop.

## Main definitions

* `Virtual.arrowNumber`: the arrow number of a cyclic word of cusps.
-/

namespace Virtual

/-- One cancellation in a cyclic word of cusps: the first pair of cyclically consecutive cusps on
one side is deleted.  A word without such a pair is left as it is. -/
def cancelCusps (l : List Bool) : List Bool :=
  match (List.range l.length).find? fun k => (l.rotate k)[0]? == (l.rotate k)[1]? with
  | some k => (l.rotate k).drop 2
  | none => l

/-- The cyclic word of cusps `l`, each entry saying on which side of the loop the cusp lies, with
consecutive cusps on the same side cancelled until no such pair is left; the last entry and the
first are consecutive. -/
def reduceCusps (l : List Bool) : List Bool :=
  cancelCusps^[l.length] l

/-- The arrow number of a loop with cusps: `l` lists, in the order met along the loop from some
starting point, on which of the two sides of the loop each cusp lies.  Two cusps that are next to
each other along the closed loop and on the same side cancel; when no two cancel, `2 n` cusps are
left, and `n` is the arrow number.

The order of the cancellations, the starting point and the direction of travel do not matter.

See more: dye-kauffman-virtual-crossing-number p.2
See more: dye-kauffman-virtual-crossing-number p.3
Convention: a loop of a state has an even number of cusps; for a list of odd length, which no loop gives, the half is rounded down. -/
def arrowNumber (l : List Bool) : ℕ :=
  (reduceCusps l).length / 2

end Virtual
