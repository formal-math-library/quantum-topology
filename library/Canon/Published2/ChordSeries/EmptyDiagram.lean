/-
The chord diagram without chords on circles, and its class.
-/
import Canon.ChordDiagram.Space

/-!
# The chord diagram without chords

On `k` numbered oriented circles there is one chord diagram without chords. Its class spans the
part of degree zero of the space of chord diagrams; for one circle it is the unit of the algebra
of chord diagrams.

## Main definitions

* `Published2.ChordSeries.emptyDiagram k`: the diagram without chords on `k` circles.
* `Published2.ChordSeries.emptyClass R k`: its class modulo the four-term relations.
-/

noncomputable section

namespace Published2.ChordSeries

open ChordDiagram

/-- The **chord diagram without chords** on `k` numbered oriented circles.

See more: cdm-vassiliev-book p.109
Convention: the source has one circle; here there are `k` of them, and for `k = 0` the diagram is empty. -/
def emptyDiagram (k : ℕ) : OnCircles k :=
  OnCircles.mk (fun _ => []) (by simp [IsCode])

/-- The **class of the chord diagram without chords** in the space of framed chord diagrams on `k`
circles, the free module on the chord diagrams modulo the four-term relations. On one circle it is
the unit of the algebra of chord diagrams.

See more: cdm-vassiliev-book p.109
Convention: any number of circles, and coefficients in any commutative ring. -/
def emptyClass (R : Type*) [CommRing R] (k : ℕ) : Space R k :=
  Space.of R (emptyDiagram k)

end Published2.ChordSeries

end
