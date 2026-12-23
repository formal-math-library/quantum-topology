import Canon.GaussDiagram.Based

/-!
# Gauss words

The diagram of a long knot is recorded by a word: going along the knot, one writes down a letter at
every passage through a crossing, with the name of the crossing, whether the passage is over or
under, and the sign of the crossing. A double point of a singular knot is recorded by the same
means, with two passages that are not told apart. In the Gauss diagram of the knot the letters are
points on an oriented line, a crossing is an arrow from its over passage to its under passage, and a
double point is a chord.

## Main definitions

* `Published.GaussDiagram.Letter ι`: the letters, for arrows and chords with names in `ι`.
* `Published.GaussDiagram.IsGaussWord w`: every arrow and every chord of the word `w` has its two
  ends in `w`.
* `Published.GaussDiagram.ArrowsPointRight w`: every arrow has its tail before its head.
* `Published.GaussDiagram.IsDescending w`: the word is the word of a descending diagram.
* `Published.GaussDiagram.gaussWord D`: the word of a based Gauss diagram.
-/

namespace Published.GaussDiagram

variable {ι : Type*}

/-- The letters of Gauss words, for arrows and chords with names in `ι`: the tail and the head of an
arrow, and an end of a chord, each with the name and the sign of the arrow or the chord.

See more: boden-chrisman-virtual-concordance-generalized p.4
See more: cdm-vassiliev-book p.385 -/
inductive Letter (ι : Type*)
  /-- The tail of an arrow, an over passage. -/
  | tail (a : ι) (s : ℤˣ)
  /-- The head of an arrow, an under passage. -/
  | head (a : ι) (s : ℤˣ)
  /-- An end of a chord, a passage through a double point. -/
  | chordEnd (a : ι) (s : ℤˣ)
deriving DecidableEq

namespace Letter

/-- The name of the arrow or the chord of a letter. -/
def name : Letter ι → ι
  | tail a _ | head a _ | chordEnd a _ => a

/-- The letter at the other end of the same arrow or chord. -/
def opposite : Letter ι → Letter ι
  | tail a s => head a s
  | head a s => tail a s
  | chordEnd a s => chordEnd a s

/-- Whether a letter is the tail of an arrow. -/
def isTail : Letter ι → Bool
  | tail _ _ => true
  | _ => false

/-- Whether a letter is an end of a chord. -/
def isChordEnd : Letter ι → Bool
  | chordEnd _ _ => true
  | _ => false

end Letter

/-- A word is a **Gauss word**, or Gauss code, when every name that occurs in it occurs exactly
twice, with the same sign: once at the tail and once at the head of an arrow, or both times at an
end of a chord.

See more: boden-chrisman-virtual-concordance-generalized p.4
See more: cdm-vassiliev-book p.385
Convention: the word is read along an oriented line, from a base point on a closed knot; chords, for the double points of singular knots, are allowed next to the arrows. -/
def IsGaussWord [DecidableEq ι] (w : List (Letter ι)) : Prop :=
  ∀ p ∈ w, (w.filter fun q => q.name = p.name).Perm [p, p.opposite]

instance [DecidableEq ι] (w : List (Letter ι)) : Decidable (IsGaussWord w) := by
  unfold IsGaussWord
  infer_instance

/-- All arrows of the word point to the right: the tail of an arrow comes before its head. For a
knot without double points this says that its diagram is descending, every crossing being passed
first over and then under.

See more: goussarov-polyak-viro-virtual p.15 -/
def ArrowsPointRight (w : List (Letter ι)) : Prop :=
  ∀ i j : Fin w.length, w[i].isTail → w[j] = w[i].opposite → i < j

instance [DecidableEq ι] (w : List (Letter ι)) : Decidable (ArrowsPointRight w) := by
  unfold ArrowsPointRight
  infer_instance

/-- The word is **descending**: all its arrows point to the right, and no end of an arrow is
followed directly by the left end of a chord, the one of its two ends that comes first.

See more: cdm-vassiliev-book p.386
See more: goussarov-polyak-viro-virtual p.16 -/
def IsDescending (w : List (Letter ι)) : Prop :=
  ArrowsPointRight w ∧ ∀ i j : Fin w.length, (i : ℕ) + 1 = j → ¬ w[i].isChordEnd →
    w[j].isChordEnd → ∃ k < j, w[k] = w[j]

instance [DecidableEq ι] (w : List (Letter ι)) : Decidable (IsDescending w) := by
  unfold IsDescending
  infer_instance

/-- The Gauss word of a based Gauss diagram: the letters are its points in the order in which they
are met from the base point.

See more: boden-chrisman-virtual-concordance-generalized p.4
Convention: the name of an arrow is the position of its head, counted from `0`. -/
def gaussWord (D : BasedGaussDiagram) : List (Letter ℕ) :=
  List.ofFn fun i => if D.isHead i then .head i (D.sign i) else .tail (D.partner i) (D.sign i)

end Published.GaussDiagram
