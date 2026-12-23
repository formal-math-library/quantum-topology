/-
Proof of the fundamental theorem on Vassiliev invariants.
-/
import Canon.Vassiliev.Symbol.Statements
import Canon.Lemmas.Vassiliev.Fundamental.Assembly

/-!
# The fundamental theorem on Vassiliev invariants: proof

Over a field of characteristic zero the symbol identifies the quotient of the Vassiliev
invariants of knots of order at most `n` by those of order at most `n - 1` with the unframed
weight systems of order `n`.

The symbol of an invariant is an unframed weight system by the one-term and the four-term
relations. That every unframed weight system is a symbol is Kontsevich's theorem. Here values of
invariants on singular knots are computed on braids, by the theorems of Alexander and Markov,
and the invariant with a given symbol is built from a Drinfeld associator: the closure of the
image of a braid under the representation of the braid groups given by the associator, corrected
by the inverse of the zigzag of the associator on every strand. The work is done in
`Canon.Lemmas.Vassiliev.Fundamental`, `Canon.Lemmas.Braid.MarkedWord` and
`Canon.Lemmas.StrandChord`.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- Over a field `F` of characteristic zero the symbol identifies the `F`-valued Vassiliev
invariants of knots of order at most `0` with the unframed weight systems of order `0`, and the
quotient of the invariants of order at most `n + 1` by those of order at most `n` with the
unframed weight systems of order `n + 1`.

Route: the source's proof cites its Section 3.4 (the symbol is a well defined injective map on
the quotient), 4.2.2 and 4.2.3 (the symbol satisfies the one-term and the four-term relations)
and Theorem 8.8.1 (Kontsevich: every unframed weight system is the symbol of an invariant).
Section 3.4 is `Vassiliev.isSymbol_symbolMap` with `Vassiliev.ker_symbolMap` and
`Vassiliev.injective_symbolMap_zero`. 4.2.2 is `Vassiliev.braidSymbol_eq_zero_of_hasIsolatedChord`
(from `Vassiliev.cornerSum_eq_zero_of_isIsolatedChord`, the source's argument) and 4.2.3 is
`Braid.MarkedWord.mem_weightSystem_of_altSum`; together they are
`Vassiliev.braidSymbol_mem_unframedWeightSystem`. Theorem 8.8.1 is
`Vassiliev.surjective_symbolMap`, and the isomorphisms are put together in
`Vassiliev.exists_linearEquiv_isSymbol`. Departures. (1) Values on singular knots are computed
on braids: by the theorems of Alexander and Markov (`Vassiliev.exists_isClosure_knot`,
`Braid.markovEquiv_of_equivalent_closures`) an invariant of knots is a function of braids that is
invariant under the Markov moves; every singular knot is the closure of a marked braid word with
the same chord diagram (`Vassiliev.exists_markedWord_chordDiagram_of_knot`), every marked word
with one closed strand comes from a singular knot (`Braid.MarkedWord.exists_isSingCurve`), and
the alternating sum of such a function over a marked word depends only on the chord diagram of
the word (`Braid.MarkedWord.altSum_eq_of_chordDiagramFrom_eq`). (2) In place of the Kontsevich
integral of Theorem 8.8.1 the invariant with a given symbol is built from a Drinfeld associator,
which exists over every field of characteristic zero (`StrandChord.exists_isAssociator`, from the
Knizhnik–Zamolodchikov equation): the closure of the image of a braid under the representation
of the braid groups given by the associator, times the inverse of the zigzag of the associator
on every strand, is invariant under the Markov moves up to isolated chords, and its alternating
sums over marked words start with the chord diagrams of the words
(`Braid.MarkedWord.exists_markovFunction`). (3) The sources work over the real and over the
complex numbers; the proof holds over every field of characteristic zero. -/
theorem exists_linearEquiv_unframedWeightSystem_isSymbol_proved (F : Type*) [Field F]
    [CharZero F] :
    (∃ e : ↥(invariantsOfOrderLE F 1 0) ≃ₗ[F] ↥(ChordDiagram.unframedWeightSystem F 0),
      ∀ (v : ↥(invariantsOfOrderLE F 1 0)) (D : {D : ChordDiagram.OnCircles 1 // D.order = 0}),
        IsSymbolAt v.1 D.1 ((e v).1 D)) ∧
    ∀ n : ℕ, ∃ e : (↥(invariantsOfOrderLE F 1 (n + 1)) ⧸
        (invariantsOfOrderLE F 1 n).submoduleOf (invariantsOfOrderLE F 1 (n + 1))) ≃ₗ[F]
          ↥(ChordDiagram.unframedWeightSystem F (n + 1)),
      ∀ (v : ↥(invariantsOfOrderLE F 1 (n + 1)))
        (D : {D : ChordDiagram.OnCircles 1 // D.order = n + 1}),
        IsSymbolAt v.1 D.1 ((e (Submodule.Quotient.mk v)).1 D) :=
  exists_linearEquiv_isSymbol

end Vassiliev
