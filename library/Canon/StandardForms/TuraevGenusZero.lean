/-
The Turaev genus and alternation of links given by diagrams up to Reidemeister moves.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.TuraevGenus.Genus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Turaev genus and alternation of combinatorial links

A link may be given combinatorially, as a diagram up to relabelling and the three Reidemeister
moves.  This file defines the two properties of such a class that are read off its diagrams: the
least Turaev genus, and whether one of the diagrams is alternating.

## Main definitions

* `StandardForms.TuraevGenusZero.linkTuraevGenus D`: the Turaev genus of the link of `D`.
* `StandardForms.TuraevGenusZero.IsAlternatingLink D`: the link of `D` is alternating.

For links in `ℝ³` the corresponding notions are `Knot.Link.turaevGenus` and
`Knot.Link.IsAlternating`.
-/

namespace StandardForms.TuraevGenusZero

open Diagram

/-- The Turaev genus of the link of the diagram `D`: the minimum of the Turaev genera
`Diagram.PD.turaevGenus` of the diagrams that are Reidemeister equivalent to `D`.

See more: dfkls-jones-polynomial-graphs p.6
Convention: a link is a class of diagram codes under relabelling and Reidemeister moves, given by any of its diagrams; a diagram in several pieces, crossingless circles included, counts with the sum of the genera of its pieces. -/
noncomputable def linkTuraevGenus (D : PD) : ℕ :=
  sInf {g : ℕ | ∃ D' : PD, D.ReidemeisterEquivalent D' ∧ D'.turaevGenus = (g : ℤ)}

/-- The link of the diagram `D` is alternating: some diagram that is Reidemeister equivalent to
`D` is alternating.

See more: cdm-vassiliev-book p.22
Convention: a link is a class of diagram codes under relabelling and Reidemeister moves; it may have several components and be split, and a diagram without crossings is alternating. -/
def IsAlternatingLink (D : PD) : Prop :=
  ∃ D' : PD, D.ReidemeisterEquivalent D' ∧ D'.IsAlternating

end StandardForms.TuraevGenusZero
