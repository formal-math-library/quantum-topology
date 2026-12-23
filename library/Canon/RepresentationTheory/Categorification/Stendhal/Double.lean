import Canon.KLR.DoubleStendhalTriple
import Mathlib.Data.Finsupp.Defs

/-!
# Boundaries of double Stendhal diagrams

For double Stendhal diagrams: the labels of the red strands along a horizontal line, and the lines
all of whose black strands point down.
-/

universe u v w

noncomputable section

open KLR KLR.DoubleStendhalDiagram

namespace Stendhal

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-- The list `λ` of a double Stendhal triple (Definition 4.23): the labels of the red strands
along a horizontal line of a double Stendhal diagram, read from left to right.

See more: webster-knot-invariants-higher-rep p.39
Convention: the triple is written as one word in the red and black labels, in the order of the strands; this is the list of its red labels alone. -/
def DoubleWord.redLabels (s : List (Letter D)) : List D.dominantWeights :=
  s.filterMap Sum.getRight?

/-- No black strand along the horizontal line points upward.

See more: webster-knot-invariants-higher-rep p.42
See more: webster-knot-invariants-higher-rep p.43
See more: webster-knot-invariants-higher-rep p.42 -/
def DoubleWord.IsDownward (s : List (Letter D)) : Prop :=
  ∀ i : I, black D i true ∉ s

end Stendhal
