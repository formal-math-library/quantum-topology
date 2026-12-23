/-
Cables of a knot diagram that is cut open.
-/
import Canon.Lemmas.Diagram.CableSide
import Canon.Tangle.PlanarDiagram

/-!
# Cables of long knots

A knot diagram that is cut open at a point of an arc is the diagram of a long knot, a tangle with
one end point on the bottom line and one on the top line.  In its `k`-cable the long knot is drawn
`k` times.  This is the `k`-cable of the knot diagram, cut open across the `k` copies of the arc.

## Main definitions

* `Published2.LongCable.IsCutOpen P x T`: the tangle diagram `T` is the link diagram `P`, cut open
  across the arcs at the ends `x 0, …, x (k - 1)`.
* `Published2.LongCable.IsLongCable D d T`: the tangle diagram `T` is the `k`-cable of the knot
  diagram `D`, cut open across the copies of the arc at the end `d`.
-/

namespace Published2.LongCable

/-- The tangle diagram `T`, with `k` end points on the bottom line and `k` on the top line, is the
link diagram `P`, **cut open** across `k` arcs.  The arc with the number `p` starts at the crossing
of the dart `x p`.  There it is now joined to the `p`-th end point of the bottom line, and at its
other end to the `p`-th end point of the top line.  All other arcs, the crossings and the components
without crossings are those of `P`.

See more: standard notion (D. Rolfsen, Knots and Links)
Convention: the crossings of `T` are those of `P` up to a bijection `e`; as `T` is a diagram in the strip, the arcs that are cut lie side by side, in the order of their numbers. -/
def IsCutOpen (P : Diagram.PD) {k : ℕ} (x : Fin k → P.Dart) (T : TangleB.PD k k) : Prop :=
  ∃ e : P.Crossing ≃ T.Crossing,
    (∀ p, T.edge (Sum.inr (Sum.inl p)) = Sum.inl (e (x p).1, (x p).2)) ∧
      (∀ p, T.edge (Sum.inr (Sum.inr p)) = Sum.inl (e (P.edge (x p)).1, (P.edge (x p)).2)) ∧
        (∀ y, (∀ p, y ≠ x p ∧ y ≠ P.edge (x p)) →
          T.edge (Sum.inl (e y.1, y.2)) = Sum.inl (e (P.edge y).1, (P.edge y).2)) ∧
          (∀ c, T.oddOver (e c) = P.oddOver c) ∧ T.loops = P.loops

/-- The tangle diagram `T` with `k` strands is the **`k`-cable of a long knot**.  The long knot is
the knot diagram `D`, cut open at a point of the arc that starts at the dart `d`.  Its `k`-cable is
the blackboard cable of `D` with `k` parallel copies, cut open across the `k` copies of this arc.

See more: glw-annular-khovanov-homology p.28
See more: futer-kalfagianni-purcell-slopes p.4
See more: futer-kalfagianni-purcell-slopes p.4
See more: futer-kalfagianni-purcell-slopes p.5
See more: kalfagianni-tran-knot-cabling p.9
Convention: the long knot comes up from the bottom line to the end `d` of the arc, and the copies are numbered from left to right; `D` may have further components, of which `k` copies are drawn as well. -/
def IsLongCable (D : Diagram.PD) (d : D.Dart) {k : ℕ} (T : TangleB.PD k k) : Prop :=
  IsCutOpen (D.cable fun _ ↦ k) (fun p : Fin k ↦ D.cableDart (fun _ ↦ k) (D.cableEntry _ d p)
    (D.cableEntry_valid _ d p ⟨p.pos, p.pos⟩ p.2)) T

end Published2.LongCable
