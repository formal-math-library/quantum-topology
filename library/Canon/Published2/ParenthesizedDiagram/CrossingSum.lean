/-
The signed number of crossings between two components of a link diagram.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Mathlib.Algebra.BigOperators.Fin

/-!
# Crossings between two components

The linking number of two components of an oriented link is half the sum of the signs of the
crossings between them in a diagram. This sum is given here for decomposed parenthesised diagrams.

## Main definition

* `Published2.ParenthesizedDiagram.crossingSum D a b`: the sum of the signs of the crossings between
  the components `a` and `b` of the diagram `D`.
-/

namespace Published2.ParenthesizedDiagram

open Kontsevich

/-- The sum of the signs of the crossings between two different components `a` and `b` of an
oriented link diagram, which is twice their linking number. It does not matter which of the two
passes over the other. The diagram is a decomposed parenthesised one: a level with a crossing counts
if one of its two strands belongs to `a` and the other to `b`. For `a = b` the sum is the writhe of
the component.

Original citation: Rolfsen, Knots and Links.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628,
Proposition 2.2.1; Elhamdadi, Hajij and Istvan, Framed knots, arXiv:1910.10257, Definition 3.1;
Przytycki, 3-coloring and other elementary invariants of knots, arXiv:math/0608172, Definition 0.1
Convention: a crossing is positive if the strand from the bottom left to the top right passes over and both strands run upwards or both run downwards; exchanging the strands or reversing one of them changes the sign. -/
def crossingSum {k : ℕ} (D : ParenthesizedDiagram k) (a b : Fin k) : ℤ :=
  ∑ j : Fin D.levels.length,
    match D.levels[j] with
    | .crossing pos _ i =>
      if ((j : ℕ), i) ∈ D.walk a ∧ ((j : ℕ), i + 1) ∈ D.walk b ∨
          ((j : ℕ), i) ∈ D.walk b ∧ ((j : ℕ), i + 1) ∈ D.walk a then
        if pos = (D.isUp (j, i) == D.isUp (j, i + 1)) then 1 else -1
      else 0
    | _ => 0

end Published2.ParenthesizedDiagram
