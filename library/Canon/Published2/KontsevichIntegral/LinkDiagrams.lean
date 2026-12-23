import Canon.Kontsevich.Combinatorial.Diagram

/-!
# Parenthesised diagrams of the unknot and of the Hopf link

The simplest decomposed parenthesised diagrams of links, from which the combinatorial Kontsevich
integral is computed: a plane circle, and a plane circle with a small ring round its left side.

## Main definitions

* `Published2.KontsevichIntegral.unknotDiagram`: the unknot, without crossings.
* `Published2.KontsevichIntegral.hopfDiagram`: the Hopf link, with two crossings.
-/

open Kontsevich (ParenthesizedDiagram)

namespace Published2.KontsevichIntegral

/-- The **planar diagram of the unknot**: a circle without crossings, cut into a maximum and a
minimum. It is directed anticlockwise, downwards on its left side.

See more: standard textbooks
Convention: the points of the only cut, numbered from the left, are `0`, where the circle runs downwards, and `1`, where it runs upwards. -/
def unknotDiagram : ParenthesizedDiagram 1 where
  slices :=
    let p : NonAssocWord Bool := .of false * .of true
    [⟨.cap (.of ()) 0 (hi := by decide), 1, p, rfl, rfl, by decide⟩,
      ⟨.cup (.of ()) 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]
  walk := fun _ => [(1, 0), (1, 1)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 0), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

/-- The **diagram of the Hopf link** made of a plane circle, the component `0`, and a small ring
round its left side, the component `1`, both directed anticlockwise. Below the maximum of the
circle the ring is born on the right of its left side, as the innermost pair of `(x (x x)) x`. One
move brings the brackets to `((x x) x) x`, the left side of the ring crosses that of the circle
twice with the same type, the brackets move back, and the ring and the circle are closed.

See more: cdm-vassiliev-book p.340
Convention: for `positive = true` both crossings are positive and the linking number is `1`, as in the source; for `positive = false` it is the mirror image, with linking number `-1`. -/
def hopfDiagram (positive : Bool) : ParenthesizedDiagram 2 where
  slices :=
    let x : FreeMagma Unit := .of ()
    let p : NonAssocWord Bool := .of false * .of true
    let q : NonAssocWord Bool := .of false * p * .of true
    let r : NonAssocWord Bool := .of false * .of false * .of true * .of true
    [⟨.cap x 0 (hi := by decide), 1, p, rfl, rfl, by decide⟩,
      ⟨.cap (x * x * x) 1 (hi := by decide), p, q, rfl, rfl, by decide⟩,
      ⟨.move false (x * x) 0 x x x (hi := by decide), q, r, rfl, rfl, by decide⟩,
      ⟨.crossing positive (x * x * x) 0 (hi := by decide), r, r, rfl, rfl,
        by revert positive; decide⟩,
      ⟨.crossing positive (x * x * x) 0 (hi := by decide), r, r, rfl, rfl,
        by revert positive; decide⟩,
      ⟨.move true (x * x) 0 x x x (hi := by decide), r, q, rfl, rfl, by decide⟩,
      ⟨.cup (x * x * x) 1 (hi := by decide), q, p, rfl, rfl, by decide⟩,
      ⟨.cup x 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]
  walk :=
    ![[(1, 0), (2, 0), (3, 0), (4, 1), (5, 0), (6, 0), (7, 0), (7, 1), (6, 3), (5, 3), (4, 3),
        (3, 3), (2, 3), (1, 1)],
      [(2, 1), (3, 1), (4, 0), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2), (2, 2)]]
  joins := rfl
  walk_follows := Fin.forall_fin_two.2
    ⟨⟨(1, true, 0), by revert positive; decide, by revert positive; decide⟩,
      ⟨(2, true, 1), by revert positive; decide, by revert positive; decide⟩⟩
  exhausts := by revert positive; decide
  walk_ne_nil := by decide
  walk_start := Fin.forall_fin_two.2
    ⟨by revert positive; decide, by revert positive; decide⟩

end Published2.KontsevichIntegral
