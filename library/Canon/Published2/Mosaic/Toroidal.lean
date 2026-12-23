/-
Mosaic tiles, toroidal knot mosaics, the smoothings of a crossing and the components of the link.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Knot mosaics on the torus

A link diagram on the torus can be drawn with eleven kinds of square tiles. The sides of a tile are
numbered counterclockwise: `0` is the right side, `1` the top, `2` the left side and `3` the bottom.

## Main definitions

* `Published2.Mosaic.Tile`: the eleven tiles, with their connection rule `Tile.exit`.
* `Published2.Mosaic.Toroidal m n`: the knot mosaics with `m` rows and `n` columns on the torus.
* `Published2.Mosaic.Toroidal.smooth`: the two smoothings of a crossing.
* `Published2.Mosaic.Toroidal.numComponents`: the number of components of the link.
-/

namespace Published2.Mosaic

/-- The eleven mosaic tiles. A tile is a square on which at most two arcs are drawn, each between
the midpoints of two sides: no arc, one arc around a corner, one straight arc, two arcs around
opposite corners, or two straight arcs that cross, one of them above the other.

See more: S. J. Lomonaco and L. H. Kauffman, Quantum knots and mosaics, Quantum Inf. Process. 7 (2008) -/
inductive Tile
  | blank
  | leftBottom
  | bottomRight
  | rightTop
  | topLeft
  | horizontal
  | vertical
  | leftBottomRightTop
  | topLeftBottomRight
  | horizontalOver
  | verticalOver
  deriving DecidableEq

/-- The connection rule of a tile: a strand that enters the tile `t` at the midpoint of the side `s`
leaves it at the side `t.exit s`. The value is `none` if no arc of the tile ends at `s`; otherwise
the midpoint of `s` is a connection point of the tile.

See more: S. J. Lomonaco and L. H. Kauffman, Quantum knots and mosaics, Quantum Inf. Process. 7 (2008)
Convention: the sides are numbered counterclockwise, 0 for the right side, 1 for the top, 2 for the left side and 3 for the bottom; a table lists the exits for the sides 0, 1, 2, 3. -/
def Tile.exit : Tile → Fin 4 → Option (Fin 4)
  | blank => ![none, none, none, none]
  | leftBottom => ![none, none, some 3, some 2]
  | bottomRight => ![some 3, none, none, some 0]
  | rightTop => ![some 1, some 0, none, none]
  | topLeft => ![none, some 2, some 1, none]
  | horizontal => ![some 2, none, some 0, none]
  | vertical => ![none, some 3, none, some 1]
  | leftBottomRightTop => ![some 1, some 0, some 3, some 2]
  | topLeftBottomRight => ![some 3, some 2, some 1, some 0]
  | horizontalOver => ![some 2, some 3, some 0, some 1]
  | verticalOver => ![some 2, some 3, some 0, some 1]

/-- A knot mosaic on the torus with `m` rows and `n` columns: a matrix of tiles, with rows counted
downwards and columns to the right, both cyclically, so that opposite edges of the rectangle are
glued to a torus. Every tile is suitably connected: at each side that two tiles share, either both
have a connection point or neither.

See more: M. J. Carlisle and M. S. Laufer, On upper bounds for toroidal mosaic numbers, Quantum Inf. Process. 12 (2013)
Convention: sides are numbered as for the connection rule, 0 for right, 1 for top, 2 for left and 3 for bottom; the numbers of rows and columns may differ. -/
structure Toroidal (m n : ℕ) [NeZero m] [NeZero n] where
  /-- The tile in a given row and column. -/
  tile : ZMod m → ZMod n → Tile
  /-- A tile and the next one in its row fit together. -/
  connected_row : ∀ i j, (tile i j).exit 0 = none ↔ (tile i (j + 1)).exit 2 = none
  /-- A tile and the next one in its column fit together. -/
  connected_column : ∀ i j, (tile i j).exit 3 = none ↔ (tile (i + 1) j).exit 1 = none

/-- The tile that replaces a crossing when it is smoothed: two arcs around opposite corners. The
`A`-smoothing, for `false`, joins each end of the upper strand to the end of the lower strand that
comes next clockwise. The `B`-smoothing, for `true`, joins it to the one that comes next
counterclockwise. A tile without a crossing stays as it is.

See more: futer-kalfagianni-purcell-slopes p.2
Convention: `false` stands for the A-resolution, or 0-resolution, and `true` for the B-resolution, or 1-resolution. -/
def Tile.smooth (t : Tile) (b : Bool) : Tile :=
  match t, b with
  | horizontalOver, false => topLeftBottomRight
  | horizontalOver, true => leftBottomRightTop
  | verticalOver, false => leftBottomRightTop
  | verticalOver, true => topLeftBottomRight
  | t, _ => t

namespace Toroidal

variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem exit_smooth_eq_none (t : Tile) (b : Bool) (s : Fin 4) :
    (t.smooth b).exit s = none ↔ t.exit s = none := by
  revert s
  cases b <;> cases t <;> decide

/-- The mosaic in which the crossing in row `i` and column `j` is smoothed, as `Tile.smooth` says;
all other tiles stay as they are.

See more: futer-kalfagianni-purcell-slopes p.2 -/
def smooth (M : Toroidal m n) (i : ZMod m) (j : ZMod n) (b : Bool) : Toroidal m n where
  tile i' j' := if i' = i ∧ j' = j then (M.tile i' j').smooth b else M.tile i' j'
  connected_row i' j' := by
    split_ifs <;> simp only [exit_smooth_eq_none, M.connected_row]
  connected_column i' j' := by
    split_ifs <;> simp only [exit_smooth_eq_none, M.connected_column]

/-- The connection points of a mosaic, counted once for each tile that they lie on: a tile, given
by its row and column, with a side at which one of its arcs ends.

See more: S. J. Lomonaco and L. H. Kauffman, Quantum knots and mosaics, Quantum Inf. Process. 7 (2008) -/
def ConnectionPoint (M : Toroidal m n) : Type :=
  {p : ZMod m × ZMod n × Fin 4 // (M.tile p.1 p.2.1).exit p.2.2 ≠ none}

/-- Two connection points are equivalent if they lie on the same strand: one comes from one to the
other by following arcs, straight through each crossing, from tile to tile. This is the least
equivalence relation that relates the two ends of each arc, the right side of each tile to the left
side of the next one in its row, and its bottom to the top of the next one in its column.

See more: standard textbooks
Convention: sides are numbered 0 for right, 1 for top, 2 for left and 3 for bottom. -/
def componentSetoid (M : Toroidal m n) : Setoid M.ConnectionPoint :=
  Relation.EqvGen.setoid fun p q =>
    match p.1, q.1 with
    | (i, j, s), (i', j', s') =>
      i' = i ∧ j' = j ∧ (M.tile i j).exit s = some s' ∨
      i' = i ∧ j' = j + 1 ∧ s = 0 ∧ s' = 2 ∨
      i' = i + 1 ∧ j' = j ∧ s = 3 ∧ s' = 1

/-- The components of the link that a mosaic draws.

See more: standard textbooks -/
def Component (M : Toroidal m n) : Type :=
  Quotient M.componentSetoid

/-- The number of components of the link that a mosaic draws.

See more: standard textbooks -/
noncomputable def numComponents (M : Toroidal m n) : ℕ :=
  Nat.card M.Component

end Toroidal

end Published2.Mosaic
