/-
The disjoint union of two chord diagrams on circles.
-/
import Canon.Lemmas.Links2.ChordUnion

/-!
# The disjoint union of two chord diagrams

A chord diagram on `a` circles and a chord diagram on `b` circles, placed side by side, form a chord
diagram on `a + b` circles.

## Main definitions

* `Published2.ChordUnion.diagram D E`: the disjoint union of two chord diagrams.
-/

noncomputable section

namespace Published2.ChordUnion

open ChordDiagram

variable {a b : ℕ}

/-- The disjoint union of a chord diagram `D` on `a` circles and a chord diagram `E` on `b` circles:
the chord diagram on `a + b` circles whose chords are those of `D` and those of `E`.  The circles of
`D` come first, in their order, then those of `E`.

See more: le-murakami-ohtsuki p.10
Convention: diagrams consist of chords, on numbered circles; those of the source may have trivalent vertices and lie on any 1-manifold. -/
def diagram (D : OnCircles a) (E : OnCircles b) : OnCircles (a + b) :=
  OnCircles.mk (words (Classical.choose D.2) (Classical.choose E.2))
    (isCode_words (Classical.choose_spec D.2).1 (Classical.choose_spec E.2).1)

/-- The disjoint union is read off from any Gauss codes of the two diagrams. -/
theorem diagram_mk {u : Fin a → List ℕ} {v : Fin b → List ℕ} (hu : IsCode u) (hv : IsCode v) :
    diagram (OnCircles.mk u hu) (OnCircles.mk v hv) =
      OnCircles.mk (words u v) (isCode_words hu hv) :=
  have h₁ := Classical.choose_spec (OnCircles.mk u hu).2
  have h₂ := Classical.choose_spec (OnCircles.mk v hv).2
  mk_words_congr hu h₁.1 hv h₂.1 (Subtype.ext h₁.2) (Subtype.ext h₂.2)

end Published2.ChordUnion

end
