/-
The trivial series of chord diagrams on circles.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Published2.ChordSeries.EmptyDiagram

/-!
# The trivial series of chord diagrams

A series of chord diagrams on `k` circles has one term in every degree. The trivial series has the
diagram without chords in degree zero and nothing else. For one circle it is the unit of the
completed algebra of chord diagrams, and the Kontsevich integral of the round unknot.

## Main definitions

* `Published2.ChordSeries.trivialSeries R k`: the trivial series of unframed chord diagrams.
* `Published2.ChordSeries.framedTrivialSeries R k`: the trivial series of framed chord diagrams.
-/

noncomputable section

namespace Published2.ChordSeries

open ChordDiagram

private theorem order_emptyDiagram (k : ℕ) : (emptyDiagram k).order = 0 :=
  Finset.sup_eq_bot_iff _ _ |>.2 fun w hw => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hw
    simp [standardize]

variable (R : Type*) [CommRing R] (k : ℕ)

/-- The **trivial series** of unframed chord diagrams on `k` circles: its term of degree zero is
the chord diagram without chords, and its terms of higher degree vanish. On one circle it is the
unit of the completed algebra of unframed chord diagrams.

See more: cdm-vassiliev-book p.109
Convention: the source has the unit of the algebra of framed chord diagrams on one circle; this is the corresponding series modulo the one-term relations, on any number of circles. -/
def trivialSeries : Completed R k := fun d =>
  ⟨if d = 0 then ReducedSpace.of R (emptyDiagram k) else 0, by
    split_ifs with h
    · exact Submodule.subset_span ⟨_, (order_emptyDiagram k).trans h.symm, rfl⟩
    · exact zero_mem _⟩

/-- The **trivial series** of framed chord diagrams on `k` circles: its term of degree zero is the
chord diagram without chords, and its terms of higher degree vanish. On one circle it is the unit
of the completed algebra of framed chord diagrams.

See more: cdm-vassiliev-book p.109
Convention: the source has one circle and finite sums; here there are `k` circles, and the element is taken in the graded completion. -/
def framedTrivialSeries : Space.Completed R k := fun d =>
  ⟨if d = 0 then emptyClass R k else 0, by
    split_ifs with h
    · exact Submodule.subset_span ⟨_, (order_emptyDiagram k).trans h.symm, rfl⟩
    · exact zero_mem _⟩

end Published2.ChordSeries

end
