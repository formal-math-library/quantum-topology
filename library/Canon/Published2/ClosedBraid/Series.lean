import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Published2.AssociatorBraid.Representation
import Canon.Published2.ClosedBraid.Closing
import Canon.Published2.HorizontalChords

/-!
# The series of a closed braid

An associator gives to every braid a series of chord diagrams on its strands, and with it to the
closed braid a series of chord diagrams on its circles.  Up to a factor for each maximum this is the
universal Vassiliev–Kontsevich invariant of the closed braid.

## Main definitions

* `Published2.ClosedBraid.series hΦ β b hb`: the series of the closed braid.
-/

noncomputable section

namespace Published2.ClosedBraid

open StrandChord Braid

/-- The **series of a closed braid** for a Drinfeld associator `Φ(A, B)`: the value of the closure of
the braid `β`, with its blackboard framing, under the combinatorial Kontsevich integral. The braid
itself has the series that the representation of the braid group belonging to `Φ` gives it, and this
series is closed up to chord diagrams on the circles, with the associator `Φ(t₀₁, t₁₂)` for the moves
of brackets. The value is not yet normalised: a factor for each of the `n` maxima makes it an invariant
of framed links.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.10
Convention: the source takes the Knizhnik–Zamolodchikov associator over the complex numbers, here any associator with parameter `1` is allowed; the circles are numbered by `b` as for `pattern`. -/
def series {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) {n k : ℕ} (β : BraidGroup n) (b : Fin k → Fin n)
    (hb : ∀ i, ∃! c, (BraidGroup.toPerm n β).SameCycle (b c) i) :
    ChordDiagram.Space.Completed R k :=
  closing (isAssociator_evalChords hΦ : IsAssociator R (associatorOfSeries R Φ)).unit
    (BraidGroup.toPerm n β) b hb
    (HorizontalChords.toCompletedChordAlgebra R n (AssociatorBraid.representation hΦ n β).left)

end Published2.ClosedBraid

end
