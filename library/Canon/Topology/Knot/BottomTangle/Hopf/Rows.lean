import Canon.Topology.Knot.BottomTangle.UniversalInvariant

open FundamentalTangle

noncomputable section

/-- A piece of a diagram of a tangle with `m` marked components: one of the fundamental tangles,
or a bead `(i, d)` on a vertical line, which says that the line belongs to the component `i` and
is directed downwards exactly when `d`.

See more: habiro-le-unified-simple-lie p.19
Convention: the order and the directions of the components of a closure are carried by beads. -/
abbrev DiagramPiece (m : ℕ) := FundamentalTangle ⊕ (Fin m × Bool)

namespace DiagramPiece

variable {m : ℕ}

local notation "│" => Sum.inl FundamentalTangle.vertical

/-- The numbers of end points of a piece on its top side and on its bottom side: those of its
picture, a bead lying on a vertical line.

See more: cdm-vassiliev-book p.31, habiro-le-unified-simple-lie p.19 -/
def arity : DiagramPiece m → ℕ × ℕ := Sum.elim FundamentalTangle.arity fun _ => (1, 1)

end DiagramPiece

namespace BottomTangleDiagram

variable {n : ℕ}

/-- The 1-component trivial bottom tangle diagram: one unknotted, unclasped arc `∩`.
See more: habiro-le-unified-simple-lie, §2.12.1, unnumbered (Figure 8).
Catalogue: qt-def-trivial-bottom-tangle. -/
def trivial : BottomTangleDiagram 1 where
  rows := [[.localMax]]
  widths := by decide
  ends := by decide
  covers := by decide

end BottomTangleDiagram

end
