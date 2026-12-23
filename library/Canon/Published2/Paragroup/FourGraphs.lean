import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Four graphs around a square and biunitary connections

Ocneanu describes a subfactor by four bipartite graphs around a square: an upper graph between
the vertex sets `V₀` and `V₁`, a lower graph between `V₂` and `V₃`, and vertical edges between
`V₀` and `V₂` and between `V₁` and `V₃`.  A cell is a closed path of length four around the square,
and a connection gives a complex number to every cell.

The upper and the lower graph are bipartite multigraphs; their sides `false` are `V₀` and `V₂`,
their sides `true` are `V₁` and `V₃`.  A cell is named by its upper edge, its left edge, its right
edge and its lower edge, the horizontal edges running from left to right.  So every cell occurs
twice, once with its left edge between `V₀` and `V₂` and once mirrored, with its left edge between
`V₁` and `V₃`, and renormalisation relates the two values.

## Main definitions

* `Published2.Paragroup.FourGraphs`: four bipartite graphs around a square, with positive weights.
* `Published2.Paragroup.FourGraphs.IsPerronFrobenius`: the weights are eigenvectors of all four.
* `Published2.Paragroup.FourGraphs.Connection`: a complex number for every cell.
* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary`: unitarity and renormalisation.
* `Published2.Paragroup.FourGraphs.Gauge`: unitary changes of the edges, acting on connections.
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup

/-- Four bipartite graphs around a square, with a positive weight on every vertex. The upper graph
joins `V₀`, its side `false`, to `V₁`, its side `true`; the lower graph joins `V₂` to `V₃` likewise;
and a vertical edge joins a vertex of the upper graph to a vertex of the lower graph on the same
side, that is `V₀` to `V₂` or `V₁` to `V₃`. Several edges may join two vertices.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: chen-standard-lambda-lattices p.66
Convention: the graphs need not be connected, and the Perron–Frobenius condition on the weights is a notion of its own. -/
structure FourGraphs (V W : Type) where
  /-- The upper graph, with the vertices `V₀` and `V₁`. -/
  upper : BipartiteMultigraph V
  /-- The lower graph, with the vertices `V₂` and `V₃`. -/
  lower : BipartiteMultigraph W
  /-- The vertical edges between two vertices. -/
  Edge : V → W → Type
  /-- There are finitely many vertical edges between two vertices. -/
  [fintypeEdge : ∀ v w, Fintype (Edge v w)]
  /-- Vertical edges can be compared. -/
  [decidableEqEdge : ∀ v w, DecidableEq (Edge v w)]
  /-- Vertical edges join vertices on the same side. -/
  side_eq : ∀ v w, Edge v w → upper.side v = lower.side w
  /-- The weights of the vertices of the upper graph. -/
  upperWeight : V → ℝ
  /-- The weights of the vertices of the lower graph. -/
  lowerWeight : W → ℝ
  /-- The weights of the upper graph are positive. -/
  upperWeight_pos : ∀ v, 0 < upperWeight v
  /-- The weights of the lower graph are positive. -/
  lowerWeight_pos : ∀ w, 0 < lowerWeight w

namespace FourGraphs

variable {V W : Type} (Γ : FourGraphs V W)

instance (v : V) (w : W) : Fintype (Γ.Edge v w) := Γ.fintypeEdge v w

instance (v : V) (w : W) : DecidableEq (Γ.Edge v w) := Γ.decidableEqEdge v w

/-- The weights satisfy the Perron–Frobenius condition: for every vertex, the weights of its
neighbours in the horizontal graph, counted with multiplicity, add up to `β` times its own weight,
and those of its neighbours along vertical edges to `d` times its own weight.

See more: amp-classification-subfactors-index p.11
See more: chen-standard-lambda-lattices p.66 -/
structure IsPerronFrobenius [Fintype V] [Fintype W] (β d : ℝ) : Prop where
  /-- The weights of the upper graph form an eigenvector with eigenvalue `β`. -/
  upper : Γ.upper.IsPerronFrobenius β Γ.upperWeight
  /-- The weights of the lower graph form an eigenvector with eigenvalue `β`. -/
  lower : Γ.lower.IsPerronFrobenius β Γ.lowerWeight
  /-- The condition for vertical edges at a vertex of the upper graph. -/
  sum_lowerWeight : ∀ v, ∑ w, Fintype.card (Γ.Edge v w) * Γ.lowerWeight w = d * Γ.upperWeight v
  /-- The condition for vertical edges at a vertex of the lower graph. -/
  sum_upperWeight : ∀ w, ∑ v, Fintype.card (Γ.Edge v w) * Γ.upperWeight v = d * Γ.lowerWeight w

/-- A connection on four graphs: a complex number for every cell, that is for every upper edge from
`a` to `b`, left edge from `a` to `c`, right edge from `b` to `d` and lower edge from `c` to `d`.

See more: amp-classification-subfactors-index p.11 -/
abbrev Connection : Type :=
  ∀ ⦃a b : V⦄ ⦃c d : W⦄,
    Fin (Γ.upper.adj a b) → Γ.Edge a c → Γ.Edge b d → Fin (Γ.lower.adj c d) → ℂ

variable {Γ}

/-- The matrix of the values on the cells with upper left corner `a` and lower right corner `d`. Its
rows are the paths from `a` down and then right to `d`, its columns the paths from `a` right and
then down to `d`.

See more: amp-classification-subfactors-index p.11 -/
def Connection.block (α : Γ.Connection) (a : V) (d : W) :
    Matrix (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d))
      (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) ℂ :=
  Matrix.of fun x y => α y.2.1 x.2.1 y.2.2 x.2.2

/-- A connection is biunitary when it satisfies Ocneanu's two conditions. Unitarity: for every
upper left corner and every lower right corner the values form a unitary matrix from the paths one
way around the cell to the paths the other way around. Renormalisation: the value of the mirrored
cell is the conjugate of the value of the cell, times the square root of the product of the weights
of its upper left and lower right corners over the product of those of the other two.

See more: amp-classification-subfactors-index p.11
See more: asaeda-haagerup-exotic-subfactors p.28 -/
structure Connection.IsBiunitary [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (α : Γ.Connection) : Prop where
  /-- The rows of every block are orthonormal. -/
  block_mul_conjTranspose : ∀ a d, α.block a d * (α.block a d)ᴴ = 1
  /-- The columns of every block are orthonormal. -/
  conjTranspose_mul_block : ∀ a d, (α.block a d)ᴴ * α.block a d = 1
  /-- The value of the mirrored cell. -/
  renormalization : ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c)
    (n : Γ.Edge b d) (l : Fin (Γ.lower.adj c d)),
    α (k.cast (Γ.upper.adj_comm a b)) n m (l.cast (Γ.lower.adj_comm c d)) =
      (√(Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c)) : ℝ) *
        conj (α k m n l)

variable (Γ)

/-- A gauge on four graphs: a unitary matrix on the edges between any two vertices, where the matrix
for a horizontal edge run backwards is the complex conjugate one.

See more: chen-standard-lambda-lattices p.68 -/
structure Gauge where
  /-- The matrices for the edges of the upper graph. -/
  upper : ∀ a b, Matrix.unitaryGroup (Fin (Γ.upper.adj a b)) ℂ
  /-- The matrices for the edges of the lower graph. -/
  lower : ∀ c d, Matrix.unitaryGroup (Fin (Γ.lower.adj c d)) ℂ
  /-- The matrices for the vertical edges. -/
  vertical : ∀ a c, Matrix.unitaryGroup (Γ.Edge a c) ℂ
  /-- An edge of the upper graph run backwards. -/
  upper_cast : ∀ a b k k', (upper b a).1 (k.cast (Γ.upper.adj_comm a b))
    (k'.cast (Γ.upper.adj_comm a b)) = conj ((upper a b).1 k k')
  /-- An edge of the lower graph run backwards. -/
  lower_cast : ∀ c d l l', (lower d c).1 (l.cast (Γ.lower.adj_comm c d))
    (l'.cast (Γ.lower.adj_comm c d)) = conj ((lower c d).1 l l')

variable {Γ}

/-- The action of a gauge on a connection: every block is multiplied on the left by the adjoint of
the matrices of the left and lower edges, and on the right by the matrices of the upper and right
edges.

See more: asaeda-haagerup-exotic-subfactors p.20
See more: chen-standard-lambda-lattices p.68 -/
noncomputable def Gauge.act (u : Γ.Gauge) (α : Γ.Connection) : Γ.Connection :=
  fun a b c d k m n l => ∑ k', ∑ m', ∑ n', ∑ l',
    conj ((u.vertical a c).1 m' m) * conj ((u.lower c d).1 l' l) * α k' m' n' l' *
      (u.upper a b).1 k' k * (u.vertical b d).1 n' n

end FourGraphs

end Published2.Paragroup
