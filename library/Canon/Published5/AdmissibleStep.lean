/-
Steps between admissible diagrams of a link.
-/
import Canon.Published5.LinkDiagram

/-!
# Admissible steps

Two admissible diagrams of one oriented link are joined by Heegaard moves and free stabilisations,
and the moves can be chosen so that every diagram on the way is admissible.  The maps between the
link Floer complexes are defined for the single steps of such a chain.

## Main definition

* `Published5.LinkDiagram.IsAdmissibleStep P Q`: one step, to an admissible diagram.
-/

namespace Published5.LinkDiagram

variable {l : ℕ}

/-- The link diagram `Q` comes from `P` by an *admissible step*: it is obtained from `P` by one
Heegaard move or one free stabilisation, and it is admissible.  Two diagrams are joined by a chain
of these steps when the first is admissible and every diagram on the way is.

See more: manolescu-ozsvath-sarkar-combinatorial p.14 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: the condition is on the result alone, so that in a chain of steps from an admissible diagram it is asked of every diagram once; admissible means that every nonzero periodic domain that vanishes at the basepoints `w` takes both signs, whatever its values at the points `z`. -/
def IsAdmissibleStep (P Q : LinkDiagram l) : Prop :=
  P.IsStep Q ∧ Q.IsAdmissible

end Published5.LinkDiagram
