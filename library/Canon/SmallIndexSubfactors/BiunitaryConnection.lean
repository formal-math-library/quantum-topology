/-
Biunitary connections on a square of four graphs and gauge equivalence.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Biunitary connections on four graphs

A square consists of four bipartite graphs without multiple edges between four finite sets of
weighted vertices: `top` between `X` and `Y`, `left` between `X` and `Z`, `right` between `Y` and
`U`, `bottom` between `Z` and `U`.  A cell is named by its four vertices, and a connection gives
a complex value to every cell.

## Main definitions

* `SmallIndexSubfactors.Square`: the four graphs with the weights of their vertices.
* `SmallIndexSubfactors.Square.IsBiunitary`: a connection is biunitary when both readings of the
  cells are unitary matrices, the second one after renormalisation by the weights.
* `SmallIndexSubfactors.GaugeEq`: gauge equivalence of connections.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {X Y Z U : Type}

/-- Four bipartite graphs around a square with a weight on every vertex: the data on which a
connection lives.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: amp-classification-subfactors-index p.11
Convention: the graphs have no multiple edges and may be disconnected; the weights are any real numbers, positivity and the Frobenius-Perron condition being stated where needed. -/
structure Square (X Y Z U : Type) where
  /-- The graph between `X` and `Y`. -/
  top : X → Y → Bool
  /-- The graph between `X` and `Z`. -/
  left : X → Z → Bool
  /-- The graph between `Y` and `U`. -/
  right : Y → U → Bool
  /-- The graph between `Z` and `U`. -/
  bottom : Z → U → Bool
  /-- The weights on `X`. -/
  wX : X → ℝ
  /-- The weights on `Y`. -/
  wY : Y → ℝ
  /-- The weights on `Z`. -/
  wZ : Z → ℝ
  /-- The weights on `U`. -/
  wU : U → ℝ

/-- The values on the cells of a square, named by the vertices in `X`, `U`, `Z`, `Y`. -/
abbrev Cells (X Y Z U : Type) : Type := X → U → Z → Y → ℂ

/-- The edges of a square. -/
abbrev Edge (X Y Z U : Type) : Type := (X × Y ⊕ Z × U) ⊕ (X × Z ⊕ Y × U)

/-- The product of the phases of the edges of a cell. -/
noncomputable def phase (g : Edge X Y Z U → Circle) (x : X) (u : U) (z : Z) (y : Y) : Circle :=
  g (.inl (.inl (x, y))) * g (.inl (.inr (z, u))) * g (.inr (.inl (x, z))) *
    g (.inr (.inr (y, u)))

/-- The values of the cells after a gauge. -/
noncomputable def act (g : Edge X Y Z U → Circle) (W : Cells X Y Z U) : Cells X Y Z U :=
  fun x u z y => (phase g x u z y : ℂ) * W x u z y

/-- Gauge equivalence of connections: two families of values differ by a gauge, that is, some
choice of a phase for every edge of the four graphs turns the one into the other, each cell being
multiplied by the phases of its four edges.

See more: asaeda-haagerup-exotic-subfactors p.20
Convention: this is the total equivalence, which that page's Remark takes from [O3]: gauges act on horizontal and vertical edges, so it is coarser than equivalence up to vertical gauges unless the horizontal graphs are trees; with no multiple edges the gauge unitaries are phases. -/
def GaugeEq (W W' : Cells X Y Z U) : Prop :=
  ∃ g : Edge X Y Z U → Circle, act g W = W'

namespace Square

variable (G : Square X Y Z U)

/-- The four vertices span a cell of the square. -/
abbrev IsCell (x : X) (u : U) (z : Z) (y : Y) : Prop :=
  (G.left x z && G.bottom z u && G.top x y && G.right y u) = true

/-- A biunitary connection on four graphs: the values vanish off the cells; for fixed ends in
`X` and `U` they form a unitary matrix between the middle vertices in `Z` and in `Y`; and for fixed
ends in `Z` and `Y` they do so after each value is multiplied by the square root of
`wX x * wU u / (wY y * wZ z)`. The second condition is written without square roots.

See more: amp-classification-subfactors-index p.11
See more: asaeda-haagerup-exotic-subfactors p.14
Convention: the graphs have no multiple edges, so a value is indexed by the four vertices of its cell; the Frobenius-Perron condition on the weights and their positivity are separate hypotheses, not part of biunitarity. -/
structure IsBiunitary [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq U] (W : Cells X Y Z U) : Prop where
  /-- Values off the cells vanish. -/
  eq_zero : ∀ x u z y, ¬ G.IsCell x u z y → W x u z y = 0
  /-- Rows of the first reading. -/
  sum_Y : ∀ x u z z', G.left x z → G.bottom z u → G.left x z' → G.bottom z' u →
    ∑ y, W x u z y * conj (W x u z' y) = if z = z' then 1 else 0
  /-- Columns of the first reading. -/
  sum_Z : ∀ x u y y', G.top x y → G.right y u → G.top x y' → G.right y' u →
    ∑ z, W x u z y * conj (W x u z y') = if y = y' then 1 else 0
  /-- Rows of the renormalised reading. -/
  sum_U : ∀ z y x x', G.left x z → G.top x y → G.left x' z → G.top x' y →
    ∑ u, (G.wU u : ℂ) * (W x u z y * conj (W x' u z y)) =
      if x = x' then ((G.wY y * G.wZ z / G.wX x : ℝ) : ℂ) else 0
  /-- Columns of the renormalised reading. -/
  sum_X : ∀ z y u u', G.bottom z u → G.right y u → G.bottom z u' → G.right y u' →
    ∑ x, (G.wX x : ℂ) * (W x u z y * conj (W x u' z y)) =
      if u = u' then ((G.wY y * G.wZ z / G.wU u : ℝ) : ℂ) else 0

end Square

end SmallIndexSubfactors
