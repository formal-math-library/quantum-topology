/-
Grid moves of grid diagrams whose link has labelled components.
-/
import Canon.Grid.Moves
import Mathlib.Logic.Relation

/-!
# Grid moves of labelled grid diagrams

The grid moves of Cromwell connect the grid diagrams of one link.  When the components of the link
carry labels, numbers for instance, a move has to take the labels along.  Every component of the
link drawn by a grid diagram runs through the decorations of certain columns, so the labels are
recorded column by column, and a move carries them along with the columns.

The moves of the underlying diagrams are those of `Canon.Grid.Moves`, except that the new column of
a stabilization stands next to a decoration of the row that is split; the source remarks that
these stabilizations suffice.

## Main definitions

* `Published3.LabelledGridDiagram ι n`: the grid diagrams of grid number `n` that draw a link with
  components labelled by elements of `ι`.
* `Published3.LabelledGridDiagram.IsCyclicPermutation`,
  `Published3.LabelledGridDiagram.IsCommutation`,
  `Published3.LabelledGridDiagram.IsRestrictedStabilization`: the three kinds of moves.
* `Published3.LabelledGridDiagram.Move`: a single move; the inverse of a stabilization counts.
* `Published3.LabelledGridDiagram.Equivalent`: a finite sequence of moves leads from one diagram to
  the other.
-/

namespace Published3

/-- A planar grid diagram of grid number `n` in which every component of the link that it draws
carries a label, an element of `ι`.  The link runs through the `O` and the `X` of each column, which
a vertical segment joins, so every column belongs to one component; `label i` is the label of the
component of the column `i`, and columns of the same component have the same label.

See more: most-combinatorial-link-floer p.3
See more: standard textbooks
Convention: the label of a component is recorded at each of its columns, numbered 0 to n - 1 from the left; different components may have the same label, and the numbered components of the source are the case of different labels 1, …, ℓ. -/
structure LabelledGridDiagram (ι : Type*) (n : ℕ) extends Grid.Diagram n where
  /-- The label of the component through the decorations of a column. -/
  label : Fin n → ι
  /-- Columns of the same component have the same label. -/
  label_eq : ∀ i j, toDiagram.comp i = toDiagram.comp j → label i = label j

namespace LabelledGridDiagram

open Grid.Diagram (OnOneArc splitRow)

variable {ι : Type*} {n : ℕ}

/-- The labelled grid diagram `D'` arises from `D` by a cyclic permutation: the rows of `D` are
permuted cyclically and then its columns, and every column takes the label of its component along.
For some `a` and `b` the column `i` of `D'` is the column `i + b` of `D`, with its label and with
its decorations `a` rows higher than in `D`, all numbers being taken modulo `n`.

See more: most-combinatorial-link-floer p.12
Convention: the source states the move without labels, which is the case of a single label; the shifts a and b may be zero. -/
def IsCyclicPermutation (D D' : LabelledGridDiagram ι n) : Prop :=
  ∃ a b : Fin n, D'.O = finCycle a * D.O * finCycle b ∧ D'.X = finCycle a * D.X * finCycle b ∧
    ∀ i, D'.label i = D.label (i + b)

/-- The labelled grid diagram `D'` arises from `D` by a commutation.  Either two adjacent columns
`i` and `j`, with `i < j ≤ i + 1`, exchange their decorations and their labels, where, on the
vertical circle obtained from a column by identifying its top and its bottom, the `O` and the `X` of
the column `j` both lie on one of the two arcs into which the `O` and the `X` of the column `i`
divide the circle; or two adjacent rows, whose decorations satisfy the same condition on a
horizontal circle, exchange their decorations, and every column keeps its label.

See more: most-combinatorial-link-floer p.12
Convention: the source states the move without labels, which is the case of a single label; the arcs are open, so the four decorations lie in four different rows (columns). -/
def IsCommutation (D D' : LabelledGridDiagram ι n) : Prop :=
  (∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ OnOneArc (D.O i) (D.X i) (D.O j) (D.X j) ∧
      D'.O = D.O * Equiv.swap i j ∧ D'.X = D.X * Equiv.swap i j ∧
      ∀ k, D'.label k = D.label (Equiv.swap i j k)) ∨
    ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧
      OnOneArc (D.O.symm i) (D.X.symm i) (D.O.symm j) (D.X.symm j) ∧
      D'.O = Equiv.swap i j * D.O ∧ D'.X = Equiv.swap i j * D.X ∧
      ∀ k, D'.label k = D.label k

/-- The labelled grid diagram `D'`, of grid number `n + 1`, arises from `D`, of grid number `n`, by
a restricted stabilization.  The row `j` of `D` is replaced by two adjacent rows, one of which
receives the `O` of the row `j` and the other its `X`, and a new column is inserted immediately to
the left or to the right of the column `c` of this `O` or of this `X`.  The new column gets its `O`
in the new row of the old `X` and its `X` in the new row of the old `O`.  The old columns keep their
labels, and the new column lies on the component of the row that was split and gets its label.

Here `p` is the position of the new column, so that the column `i` of `D` becomes the column
`p.succAbove i` of `D'`, and `rO` and `rX` are the new rows that receive the `O` and the `X`.

See more: most-combinatorial-link-floer p.12
Convention: restricted means that the new column stands next to a decoration of the split row, in the planar diagram; the source states the move without labels, which is the case of a single label. -/
def IsRestrictedStabilization (D : LabelledGridDiagram ι n) (D' : LabelledGridDiagram ι (n + 1)) :
    Prop :=
  ∃ (j c : Fin n) (p rO rX : Fin (n + 1)),
    (D.O c = j ∨ D.X c = j) ∧ (p = c.castSucc ∨ p = c.succ) ∧
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      (∀ i : Fin n, D'.O (p.succAbove i) = splitRow j rO (D.O i) ∧
        D'.X (p.succAbove i) = splitRow j rX (D.X i) ∧ D'.label (p.succAbove i) = D.label i) ∧
      D'.O p = rX ∧ D'.X p = rO ∧ D'.label p = D.label c

/-- The labelled grid diagram `D'` arises from `D` through one grid move: a cyclic permutation, a
commutation, a restricted stabilization (which raises the grid number by one), or a
destabilization, the inverse of a restricted stabilization (which lowers it by one).

See more: most-combinatorial-link-floer p.12
Convention: the stabilizations are the restricted ones, to which the source reduces the others. -/
inductive Move : {n m : ℕ} → LabelledGridDiagram ι n → LabelledGridDiagram ι m → Prop
  | cyclicPermutation {n : ℕ} {D D' : LabelledGridDiagram ι n} (h : D.IsCyclicPermutation D') :
      Move D D'
  | commutation {n : ℕ} {D D' : LabelledGridDiagram ι n} (h : D.IsCommutation D') : Move D D'
  | stabilization {n : ℕ} {D : LabelledGridDiagram ι n} {D' : LabelledGridDiagram ι (n + 1)}
      (h : D.IsRestrictedStabilization D') : Move D D'
  | destabilization {n : ℕ} {D : LabelledGridDiagram ι n} {D' : LabelledGridDiagram ι (n + 1)}
      (h : D.IsRestrictedStabilization D') : Move D' D

/-- The labelled grid diagrams `D` and `D'`, of grid numbers `n` and `m`, are connected by a finite
sequence of grid moves: there are labelled grid diagrams `D = D₀, D₁, …, D_k = D'`, with `k ≥ 0` and
of any grid numbers, each of which arises from the one before through one grid move.

See more: most-combinatorial-link-floer p.12
See more: standard textbooks
Convention: the source connects diagrams without labels, which is the case of a single label. -/
def Equivalent {m : ℕ} (D : LabelledGridDiagram ι n) (D' : LabelledGridDiagram ι m) : Prop :=
  Relation.ReflTransGen
    (fun E E' : (k : ℕ) × LabelledGridDiagram ι k => Move E.2 E'.2) ⟨n, D⟩ ⟨m, D'⟩

end LabelledGridDiagram

end Published3
