import Mathlib.Data.Multiset.DershowitzManna

/-!
# The graded lexicographic order of multisets

`Multiset.IsGradedLexLT s t` compares two finite multisets over an ordered type first by the
number of their elements and then, for equal numbers, by the Dershowitz–Manna order: over a
linear order this means that the greatest element in which the two multisets differ occurs more
often in `t`. Muller orders simple multicurves in this way, through an order of their curves.
-/

def Multiset.IsGradedLexLT {α : Type*} [Preorder α] (s t : Multiset α) : Prop :=
  Multiset.card s < Multiset.card t ∨
    (Multiset.card s = Multiset.card t ∧ Multiset.IsDershowitzMannaLT s t)
