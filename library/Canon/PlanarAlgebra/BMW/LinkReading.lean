/-
The strings of a list of slices of the planar algebra BMW, followed from the top.
-/
import Canon.PlanarAlgebra.BMW
import Mathlib.Data.ZMod.Defs

/-!
# Reading the strings of a list of slices labelled by `R` and `Q`

A list of slices whose boxes are labelled by the two labels of BMW is read from the top slice to
the bottom slice.  The reading follows the strings: it keeps the ends of strings that hang from
the part of the picture above a horizontal line, and records which end points of boxes the
strings join, how many closed strings without boxes there are, and the labels of the boxes.
`Canon/PlanarAlgebra/BMW/LinkDiagram.lean` makes the code of a link diagram of the reading of a
closed network.

## Main definitions

* `PlanarAlgebraB.BMW.readSlice`: one slice is read.
* `PlanarAlgebraB.BMW.partner`: the partner of an end point of a box in the pairs of a reading.
-/

namespace PlanarAlgebraB

namespace BMW

/-- The end of a string that hangs from the part of a network above a horizontal line: either
an end point of a box, given by the index of the box and a number from 0 to 3 for its upper
left, lower left, lower right and upper right end point, or the index of a string without end
points on boxes, whose two ends both hang. -/
abbrev StringEnd : Type :=
  (ℕ × ℕ) ⊕ ℕ

/-- What has been read of a network above a horizontal line: the ends of strings that cross
the line from left to right, the pairs of end points of boxes joined by a string, the number of
closed strings without boxes, the labels of the boxes (`true` for `R`), and the number of caps
met so far. -/
abbrev Reading : Type :=
  List StringEnd × List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × List Bool × ℕ

/-- The ends on a line with `old` replaced by `new`. -/
def replaceEnd (old new : StringEnd) (row : List StringEnd) : List StringEnd :=
  row.map fun t => if t = old then new else t

/-- Two hanging ends are joined, the row being the other ends on the line: two end points of
boxes become a pair; an end point of a box is handed to the other end of a string without end
points; two such strings become one; and the two ends of one such string close it up. -/
def joinEnds (t t' : StringEnd) (rd : Reading) : Reading :=
  match t, t' with
  | Sum.inl d, Sum.inl d' => (rd.1, (d, d') :: rd.2.1, rd.2.2)
  | Sum.inl d, Sum.inr m => (replaceEnd (Sum.inr m) (Sum.inl d) rd.1, rd.2)
  | Sum.inr m, Sum.inl d => (replaceEnd (Sum.inr m) (Sum.inl d) rd.1, rd.2)
  | Sum.inr m, Sum.inr m' =>
    if m = m' then (rd.1, rd.2.1, rd.2.2.1 + 1, rd.2.2.2)
    else (replaceEnd (Sum.inr m') (Sum.inr m) rd.1, rd.2)

/-- The end at place `i` of the line is taken off the line and joined to the end `t`. -/
def attach (t : StringEnd) (i : ℕ) (rd : Reading) : Reading :=
  match rd.1.drop i with
  | [] => rd
  | t' :: _ => joinEnds t t' (rd.1.eraseIdx i, rd.2)

/-- A box with the over-strand flag `b` is read at place `i`: its upper left and upper right end
points are joined to the ends at places `i` and `i + 1`, and its lower left and lower right end
points hang in their place. -/
def readBox (b : Bool) (i : ℕ) (rd : Reading) : Reading :=
  let c := rd.2.2.2.1.length
  let rd' := attach (Sum.inl (c, 3)) i (attach (Sum.inl (c, 0)) i rd)
  (rd'.1.take i ++ Sum.inl (c, 1) :: Sum.inl (c, 2) :: rd'.1.drop i, rd'.2.1, rd'.2.2.1,
    rd'.2.2.2.1 ++ [b], rd'.2.2.2.2)

/-- One slice is read: a cup joins the two ends at its place, a cap adds the two ends of a new
string, a box is read as a crossing, `R` with the over-strand flag `true`. -/
def readSlice (rd : Reading) : Slice Label → Reading
  | (i, Sum.inl false) =>
    match rd.1.drop i with
    | t :: t' :: _ => joinEnds t t' ((rd.1.eraseIdx i).eraseIdx i, rd.2)
    | _ => rd
  | (i, Sum.inl true) =>
    (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i, rd.2.1, rd.2.2.1,
      rd.2.2.2.1, rd.2.2.2.2 + 1)
  | (i, Sum.inr ⟨_, Label.R⟩) => readBox true i rd
  | (i, Sum.inr ⟨_, Label.Q⟩) => readBox false i rd

/-- The partner of an end point of a box in a list of pairs, as a dart of a code with `n`
crossings; an end point without partner is its own partner. -/
def partner (n : ℕ) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  match pairs.find? fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val) with
  | none => d
  | some p =>
    if p.1 = (d.1.1, d.2.val) then
      if h : p.2.1 < n then (⟨p.2.1, h⟩, (p.2.2 : ZMod 4)) else d
    else
      if h : p.1.1 < n then (⟨p.1.1, h⟩, (p.1.2 : ZMod 4)) else d

end BMW

end PlanarAlgebraB
