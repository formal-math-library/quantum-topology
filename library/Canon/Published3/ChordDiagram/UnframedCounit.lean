/-
The counit of the coalgebra of unframed chord diagrams.
-/
import Canon.Lemmas.Links3.ChordDiagram.OneTermOrder

/-!
# The counit of unframed chord diagrams

The space `ChordDiagram.ReducedSpace R k` of chord diagrams on `k` circles modulo the four-term and
the one-term relations is graded by the number of chords.  Its coproduct
`ChordDiagram.ReducedSpace.comul` has as counit the linear functional that takes the coefficient of
the diagram without chords: it is `1` at this diagram and `0` at every diagram with a chord.  It is
well defined, since the relations involve only diagrams with at least one chord.

## Main definitions

* `Published3.unframedCounit R k`: the counit `ε : ChordDiagram.ReducedSpace R k → R`.
-/

namespace Published3

open ChordDiagram

/-- The **counit** `ε` of the coalgebra of unframed chord diagrams on `k` circles over `R`: the
linear functional whose value at the class of a chord diagram is `1` when the diagram has no chord
and `0` when it has at least one.  So `ε` sends a combination of diagrams to the coefficient of the
diagram without chords, and vanishes on the parts of positive degree.

Convention: `k` numbered circles and any commutative ring, where the sources have one circle over a field; the sources write the counit on diagrams modulo the four-term relations alone, and this is the functional that it induces on the quotient by the one-term relations.

See more: bar-natan-vassiliev-invariants p.19
See more: cdm-vassiliev-book p.109 -/
noncomputable def unframedCounit (R : Type*) [CommRing R] (k : ℕ) : ReducedSpace R k →ₗ[R] R :=
  (fourTerm R k ⊔ oneTerm R k).liftQ
    (Finsupp.linearCombination R fun D : OnCircles k => if D.order = 0 then (1 : R) else 0)
    (fourTerm_sup_oneTerm_le_ker_order R k)

end Published3
