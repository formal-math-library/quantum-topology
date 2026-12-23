/-
Proofs of the Tait conjecture on crossing numbers of reduced alternating diagrams of knots and of
links that are not split.
-/
import Canon.Tait.Statements
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Tait.BracketSpan
import Canon.Lemmas.Tait.NonsplitLinks

/-!
# The Tait conjecture on crossing numbers: proofs

A diagram of a knot is a diagram of every knot isotopic to it, and two diagrams of one knot in
`ℝ³` are joined by Reidemeister moves (Reidemeister's theorem).  The
span of the Kauffman bracket of a connected diagram with `n` crossings is at most `4 n`, with
equality for a reduced alternating diagram, and the span does not change under Reidemeister
moves.  Hence a reduced alternating diagram of a knot has the least number of crossings among
the diagrams of that knot.  The same holds for links that are not split, all of whose diagrams are
connected.
-/

open scoped Manifold

namespace Tait

attribute [local instance 2000] chartedSpaceSelf

/-- Route: Reidemeister's theorem, then the argument of Kauffman, Murasugi and Thistlethwaite in
the form given by Turaev, run with the span of the Kauffman bracket.  The results that the
published proof cites, and the lemmas that stand for them here: Reidemeister's theorem, that two
diagrams of one knot are joined by Reidemeister moves,
`Diagram.PD.IsDiagramOf.reidemeisterEquivalent`, proved in this library through polygons in
regular position, and applied after the diagram of `K'` is read as a diagram of the isotopic
knot `K`, `Diagram.PD.IsDiagramOf.of_isotopic`; the state sum of the bracket,
`LinkPoly.kauffmanBracket_eq_stateSum`; the
invariance of the bracket under Reidemeister moves up to a factor `± A ^ k`,
`LinkPoly.unitMultiple_kauffmanBracket_of_reidemeisterEquivalent`, which rests on
`LinkPoly.kauffmanBracket_of_isOmega1`, `LinkPoly.kauffmanBracket_of_isOmega2`,
`LinkPoly.kauffmanBracket_eq_of_isOmega3` and `LinkPoly.kauffmanBracket_eq_of_iso`; the extreme
powers of `A` in the bracket come from the all-`A` and the all-`B` state at most, and exactly
from them when changing one smoothing of either state merges two circles,
`StateSum.extremes_stateSum` and `StateSum.card_le_card_of_unit_mul`; the dual state
lemma, that these two states of a connected diagram with `n` crossings have together at most
`n + 2` circles, `Diagram.PD.IsConnected.numCircles_add_numCircles_le`; equality for a connected
alternating diagram in the plane, whose state circles are its faces,
`Diagram.PD.IsAlternating.numCircles_stateOf_add`; and the adequacy of a reduced alternating
diagram, `Diagram.PD.IsAlternating.numCircles_singleton_lt` and
`Diagram.PD.IsAlternating.numCircles_erase_lt`.  They are put together in
`LinkPoly.numCrossings_le_of_kauffmanBracket_eq` and
`Tait.numCrossings_le_of_reidemeisterEquivalent`, with four remarks on codes: the code of a plane
diagram is planar, `Diagram.PD.IsDiagramOf.isPlanar`; the code of a diagram of a knot has one
component, `Diagram.PD.IsDiagramOf.numComponents_eq`; a code with one component is connected,
`Diagram.PD.isConnected_of_numComponents_eq_one`; and a planar code that is not reducible has no
nugatory crossing, `Diagram.PD.isReduced_of_not_isReducible`.
Departures: the bracket is compared without its writhe normalisation, as a factor `± A ^ k` does
not change the span, so the Jones polynomial is not named and the directions `o` and `o'` are
used only to say of which knot `D` and `D'` are diagrams; and the invariance of the bracket is
proved for all codes, so the planarity of `D'` and of the diagrams of the sequence between `D`
and `D'` is not used. -/
theorem numCrossings_le_of_isDiagramOf_proved
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsotopicB K') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOf o K) (hD' : D'.IsDiagramOf o' K') (ha : D.IsAlternating)
    (hr : ¬D.IsReducible) :
    D.numCrossings ≤ D'.numCrossings :=
  have hD'' := hD'.of_isotopic hK.symm
  numCrossings_le_of_reidemeisterEquivalent hD.isPlanar hD.numComponents_eq hD''.numComponents_eq
    ha hr (hD.reidemeisterEquivalent hD'')

/-- Route: Reidemeister's theorem, then the argument of Kauffman, Murasugi and Thistlethwaite in
the form given by Turaev, run with the span of the Kauffman bracket, as for knots.  The
results that the published proof cites, and the lemmas that stand for them here: Reidemeister's
theorem, `Diagram.PD.IsDiagramOf.reidemeisterEquivalent`, applied after the diagram of `L'` is read
as a diagram of the isotopic link `L`, `Diagram.PD.IsDiagramOf.of_isotopic`; every diagram of a link
that is not split is connected, `Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`; the
invariance of the Kauffman bracket under Reidemeister moves up to a factor `± A ^ k`,
`LinkPoly.exists_kauffmanBracket_eq_of_reidemeisterEquivalent`; the extreme powers of `A` in
the state sum of the bracket, `LinkPoly.kauffmanBracket_eq_stateSum` and
`StateSum.card_le_card_of_unit_mul`; the dual state lemma,
`Diagram.PD.IsConnected.numCircles_stateOf_add_le`, with equality for a connected alternating
diagram in the plane, `Diagram.PD.IsAlternating.numCircles_stateOf_add`; and the adequacy of a
reduced alternating diagram, `Diagram.PD.IsAlternating.numCircles_singleton_lt` and
`Diagram.PD.IsAlternating.numCircles_erase_lt`; all put together in
`AdditionalLemmas.Tait.numCrossings_le_of_not_isSplitLink`.  A planar code that is not reducible has no
nugatory crossing, `Diagram.PD.isReduced_of_not_isReducible`.
Departures, as for knots: the dual state lemma is proved by switching the smoothings one crossing at
a time, and the bracket is compared without its writhe normalisation, so the Jones polynomial is not
named. -/
theorem numCrossings_le_of_forall_isDiagramOf_proved {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ¬L.IsSplitLink) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : ¬D.IsReducible) :
    ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L' →
        D.numCrossings ≤ D'.numCrossings :=
  fun _ h _ _ hD' => AdditionalLemmas.Tait.numCrossings_le_of_not_isSplitLink hL h hD hD' ha hr

end Tait
