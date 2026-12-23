import Canon.Published3.Diagram.AbstractLinkDiagram
import Canon.Topology.Knot.Virtual.Link

/-!
# The virtual link diagram of a Gauss diagram

A Gauss diagram determines a virtual link diagram up to the moves that only displace virtual
crossings.  What is left of such a diagram when one forgets the virtual crossings is an abstract
link diagram: one crossing for each arrow, whose sign fixes the cyclic order of the four ends of
arcs there, and one arc for each step from an arrow end to the next one on its circle.

## Main definitions

* `Published3.GaussDiagram.toLinkDiagram`: the virtual link diagram of a Gauss diagram.
-/

namespace Published3.GaussDiagram

/-- The arrow end on whose strand the end `d` of an arc lies.  The four ends of arcs at the crossing
of an arrow are numbered counterclockwise from the one at which the lower strand arrives, so that
`0` and `2` lie on the lower strand, that of the head, and `1` and `3` on the upper strand, that of
the tail. -/
def strandOf {m : ℕ} (d : Fin m × ZMod 4) : Fin m × Bool :=
  (d.1, decide (d.2 = 0 ∨ d.2 = 2))

variable (A : LinkGaussDiagram)

/-- The end of an arc at which the strand of the arrow end `p` leaves its crossing.  The lower
strand leaves at `2`.  The upper strand leaves at `1` if the crossing is positive and at `-1`, that
is at `3`, if it is negative. -/
def exit (p : Fin A.m × Bool) : Fin A.m × ZMod 4 :=
  (p.1, if p.2 then 2 else ((A.sign p.1 : ℤ) : ZMod 4))

/-- The end of an arc at which the strand of the arrow end `p` arrives at its crossing: the one
opposite to the end at which it leaves. -/
def entry (p : Fin A.m × Bool) : Fin A.m × ZMod 4 :=
  (p.1, (exit A p).2 + 2)

theorem strandOf_exit (p : Fin A.m × Bool) : strandOf (exit A p) = p := by
  obtain ⟨a, b⟩ := p
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> cases b <;>
    simp [strandOf, exit, h] <;> decide

theorem strandOf_entry (p : Fin A.m × Bool) : strandOf (entry A p) = p := by
  obtain ⟨a, b⟩ := p
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> cases b <;>
    simp [strandOf, entry, exit, h] <;> decide

theorem entry_ne_exit (p q : Fin A.m × Bool) : entry A p ≠ exit A q := by
  intro h
  obtain rfl : p = q := by rw [← strandOf_entry A p, h, strandOf_exit]
  have key : ∀ i : ZMod 4, i + 2 ≠ i := by decide
  exact key _ (congrArg Prod.snd h)

theorem eq_exit_or_eq_entry (d : Fin A.m × ZMod 4) :
    d = exit A (strandOf d) ∨ d = entry A (strandOf d) := by
  obtain ⟨a, i⟩ := d
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> rcases key i with rfl | rfl | rfl | rfl <;>
    simp [strandOf, entry, exit, h] <;> decide

/-- The virtual link diagram of a Gauss diagram `A`, up to displacement of its virtual crossings.
It has one crossing for each arrow, with the sign of the arrow; the tail of the arrow lies on the
upper strand and the head on the lower one.  An arc leads from each arrow end to the next arrow end
on its oriented circle, and each circle without arrow ends is a closed curve without crossings.

See more: goussarov-polyak-viro-virtual p.4
See more: boden-karimi-classical-results-alternating p.3
Convention: the diagram is given without its virtual crossings, as an abstract link diagram; the ends of arcs at a crossing are numbered counterclockwise from the one at which the lower strand arrives. -/
def toLinkDiagram : OrientedAbstractLinkDiagram where
  numCrossings := A.m
  edge d := if d = exit A (strandOf d) then entry A (A.next (strandOf d))
    else exit A (A.next.symm (strandOf d))
  edge_edge d := by
    rcases eq_exit_or_eq_entry A d with h | h
    · rw [if_pos h, if_neg (by rw [strandOf_entry]; exact entry_ne_exit A _ _), strandOf_entry,
        Equiv.symm_apply_apply, ← h]
    · rw [if_neg (fun h' => entry_ne_exit A _ _ (h.symm.trans h')), strandOf_exit, if_pos rfl,
        Equiv.apply_symm_apply, ← h]
  edge_ne d := by
    rcases eq_exit_or_eq_entry A d with h | h
    · rw [if_pos h]
      exact fun h' => entry_ne_exit A _ _ (h'.trans h)
    · rw [if_neg (fun h' => entry_ne_exit A _ _ (h.symm.trans h'))]
      exact fun h' => entry_ne_exit A _ _ (h.symm.trans h'.symm)
  isOver d := !(strandOf d).2
  isOver_add_one _ i := by
    have key : ∀ i : ZMod 4, decide (i + 1 = 0 ∨ i + 1 = 2) = !decide (i = 0 ∨ i = 2) := by decide
    exact congrArg not (key i)
  loops := A.free
  out d := d = exit A (strandOf d)
  out_edge d := by
    rcases eq_exit_or_eq_entry A d with h | h
    · rw [if_pos h, decide_eq_true h, decide_eq_false (entry_ne_exit A _ _)]
      rfl
    · have h' : d ≠ exit A (strandOf d) := fun h' => entry_ne_exit A _ _ (h.symm.trans h')
      rw [if_neg h', decide_eq_false h', strandOf_exit, decide_eq_true rfl]
      rfl
  out_add_two c i := by
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases Int.units_eq_one_or (A.sign c) with h | h <;>
      rcases key i with rfl | rfl | rfl | rfl <;> simp [strandOf, exit, h] <;> decide

end Published3.GaussDiagram
