/-
The one-manifold underlying a sliced tangle diagram.
-/
import Canon.Lemmas.Links2.StrandPassage

/-!
# The one-manifold underlying a tangle diagram

The strands of a tangle diagram between two horizontal lines, with the crossings forgotten, are a
one-manifold whose intervals match the points of the two lines.

## Main definition

* `Published2.OneManifold.IsMatched w p q`: a strand of the diagram `w` joins the end points `p`
  and `q`.
-/

namespace Published2.OneManifold

open Diagram

/-- The **one-manifold underlying a tangle diagram** `w` matches the end point `p` with the end
point `q`: the strand that starts at `p` passes through the rows of the diagram and ends at `q`.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.45
Convention: `Sum.inl t` is the point `t` of the bottom line and `Sum.inr t` the point `t` of the top line, from the left and from `0`; closed components match nothing; orientations are left out; rows that do not fit together and numbers that are no end points are outside the source. -/
def IsMatched (w : List (List Elementary)) (p q : ℕ ⊕ ℕ) : Prop :=
  Relation.ReflTransGen (Passes w) (p.elim (fun t => (w.length, true, t)) fun t => (0, false, t))
    (q.elim (fun t => (w.length, false, t)) fun t => (0, true, t))

end Published2.OneManifold
