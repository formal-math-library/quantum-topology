/-
Colourings of unoriented link diagrams by symmetric quandles.
-/
import Canon.Published2.SymmetricQuandle.Basic
import Canon.Diagram.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Colourings of unoriented link diagrams by symmetric quandles

An arc of an unoriented diagram has two directions, and a colouring by a quandle with a good
involution gives it an element of the quandle for each of them; the two elements are exchanged by
the involution.  An arc is coloured at its darts: the colour at a dart is that of the arc through
it, directed away from the crossing.

## Main definitions

* `Published2.SymmetricQuandle.Colouring D ρ`: the colourings of the diagram `D`.
* `Published2.SymmetricQuandle.numColourings D ρ`: their number.
-/

open Quandles Diagram

namespace Published2.SymmetricQuandle

variable {X : Type*} [Quandle X]

/-- A *colouring* of the unoriented link diagram `D` by the quandle `X` with the good involution
`ρ`.  It gives an element of `X` to every directed arc, and to the arc with the opposite direction
the image of this element under `ρ`.  An over strand keeps its colour across a crossing.  If the
over strand has the colour `y` in one of its directions and the under strand, in a direction that
crosses it from right to left, has the colour `x` before the crossing, it has the colour `x * y`
behind it.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
Convention: `x * y` is written `y ◃ x`; a direction stands for the normal that points to its left; the colour at a dart is that of the arc directed away from the crossing, and a component without crossings is coloured in one fixed direction. -/
@[ext]
structure Colouring (D : PD) (ρ : GoodInvolution X) where
  /-- The colour of the arc through a dart, directed away from the crossing of the dart. -/
  dart (d : D.Dart) : X
  /-- The colour of a component without crossings. -/
  loop (i : Fin D.loops) : X
  /-- At its two ends an arc has opposite directions. -/
  dart_edge : ∀ d, dart (D.edge d) = ρ (dart d)
  /-- The over strand keeps its colour across a crossing. -/
  dart_over : ∀ d, D.isOver d = true → dart (D.opp d) = ρ (dart d)
  /-- The rule for the under strand: the dart `rot d` of the over strand has `d` on its right. -/
  dart_under : ∀ d, D.isOver d = false → dart (D.opp d) = ρ (dart (D.rot d) ◃ dart d)

/-- The *number of colourings* of an unoriented link diagram by a finite symmetric quandle.

Original citation: Kamada, Quandles with good involutions, their homologies and knot invariants.
See more: standard notion (Kamada, Oshiro, Homology groups of symmetric quandles and cocycle invariants of
links and surface-links, arXiv:0902.4277, §6 (definition of (X,ρ)-coloring); Proposition 6.1 (after
Kamada, 2007))
Convention: the value is `0` when there are infinitely many colourings. -/
noncomputable def numColourings (D : PD) (ρ : GoodInvolution X) : ℕ := Nat.card (Colouring D ρ)

end Published2.SymmetricQuandle
