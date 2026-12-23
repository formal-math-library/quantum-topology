/-
The first boundary matrix of the chain complex of a group presentation with twisted coefficients.
-/
import Mathlib.Data.Matrix.Mul

/-!
# The chain complex of a group presentation with twisted coefficients

A group presentation gives a cell complex with one vertex, an edge for every generator and a disc
for every relator.  Its chains with coefficients twisted by a representation of the group form a
complex `C₂ → C₁ → C₀` of free modules.  The first map is made of Fox derivatives of the relators,
the second is given here.

## Main definition

* `Published2.TwistedPresentation.firstBoundary ρ x`: the matrix of the map `C₁ → C₀`.
-/

namespace Published2.TwistedPresentation

variable {G α n R : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing R]

/-- The **first boundary matrix** of the cellular chain complex of a presentation of the group `G`,
with generators `x i`, and with coefficients in `Rⁿ` twisted by a representation `ρ` of `G`: the
column of the blocks `ρ (x i) - 1`.  The lift of the edge of `x i` that starts at the chosen lift of
the vertex ends at the translate of that lift by `x i`.

See more: standard ; friedl-vidussi-survey-twisted-alexander p.4
Convention: chains are row vectors, on which the matrix acts from the right, with one block of rows for each generator; the source orients the edges the other way and has the blocks with the opposite sign. -/
def firstBoundary (ρ : G →* Matrix n n R) (x : α → G) : Matrix (α × n) n R :=
  .of fun p => (ρ (x p.1) - 1) p.2

end Published2.TwistedPresentation
