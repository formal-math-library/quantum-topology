/-
Blocks, the gluing of blocks along outlets, and block-decomposable quivers.
-/
import Canon.Published3.Cluster.ArrowMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators

/-!
# Block-decomposable quivers

The quivers of triangulated surfaces are put together from six small directed graphs, the blocks.
Certain vertices of a block are its outlets, and blocks are glued by identifying outlets of
different blocks in pairs; afterwards opposite edges cancel.

A directed graph with the set of vertices `V` is given by the function `Γ : V → V → ℕ` that counts
its edges: `Γ u v` edges lead from `u` to `v`.

## Main definitions

* `Published3.Cluster.BlockType`: the types of blocks, with the number `card` of vertices, the
  edges `arrows` and the set `outlets` of each type.
* `Published3.Cluster.IsBlock t Γ`: the graph `Γ` is a block of type `t`.
* `Published3.Cluster.Block V`: the blocks whose vertices are elements of `V`.
* `Published3.Cluster.IsGluing B`: the blocks `B i` are glued along a partial matching of outlets.
* `Published3.Cluster.gluedGraph B`: the glued graph, before opposite edges cancel.
* `Published3.Cluster.IsBlockDecomposable Γ`: the graph `Γ` is block-decomposable.
* `Published3.Cluster.IsBlockDecomposition B M`: the blocks `B i` are a block decomposition of the
  quiver with the matrix `M`.
* `Published3.Cluster.IsBlockDecomposableQuiver M`: the quiver with the matrix `M` has a block
  decomposition; it need not be connected.
-/

namespace Published3.Cluster

/-- The types of blocks.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
inductive BlockType : Type
  /-- An edge. -/
  | I
  /-- An oriented triangle. -/
  | II
  /-- Two edges into the same vertex. -/
  | IIIa
  /-- Two edges out of the same vertex. -/
  | IIIb
  /-- Two oriented triangles with a common edge. -/
  | IV
  /-- Four oriented triangles around a vertex. -/
  | V
  deriving DecidableEq

namespace BlockType

/-- The number of vertices of the blocks of type `t`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
def card : BlockType → ℕ
  | I => 2
  | II | IIIa | IIIb => 3
  | IV => 4
  | _ => 5

/-- The edges of the block of type `t`, each as the pair of the numbers of its source and of its
target. -/
def edges : BlockType → List (ℕ × ℕ)
  | I => [(0, 1)]
  | II => [(0, 1), (1, 2), (2, 0)]
  | IIIa => [(1, 0), (2, 0)]
  | IIIb => [(0, 1), (0, 2)]
  | IV => [(1, 0), (0, 2), (2, 1), (0, 3), (3, 1)]
  | _ => [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (4, 0)]

/-- The block of type `t`, as the number of edges from the vertex `a` to the vertex `b`.

* Type I: the edge `0 → 1`.
* Type II: the oriented triangle `0 → 1 → 2 → 0`.
* Type IIIa: the edges `1 → 0` and `2 → 0`; type IIIb: the edges `0 → 1` and `0 → 2`.
* Type IV: the triangles `1 → 0 → 2 → 1` and `1 → 0 → 3 → 1`, with the edge `1 → 0` in common.
* Type V: the triangles `0 → a → b → 0` with `a = 1, 2` and `b = 3, 4`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49
Convention: the vertices are numbered from `0`, the outlets first. -/
def arrows (t : BlockType) (a b : Fin t.card) : ℕ :=
  t.edges.count ((a : ℕ), (b : ℕ))

/-- The *outlets* of the block of type `t`: all vertices in the types I and II, the common vertex of
the edges in the types IIIa and IIIb, the ends of the common edge of the triangles in the type IV,
and the common vertex of the triangles in the type V.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
def outlets (t : BlockType) : Finset (Fin t.card) :=
  {a | (a : ℕ) < match t with
    | I | IV => 2
    | II => 3
    | _ => 1}

end BlockType

/-- The directed graph `Γ` is a *block of type `t`*: it is isomorphic to the graph of this type.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
def IsBlock (t : BlockType) {V : Type*} (Γ : V → V → ℕ) : Prop :=
  ∃ e : V ≃ Fin t.card, ∀ u v, Γ u v = t.arrows (e u) (e v)

/-- A *block whose vertices are elements of `V`*.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49
Convention: the isomorphism with the block of the figure is part of the data. -/
structure Block (V : Type*) where
  /-- The type of the block. -/
  type : BlockType
  /-- The vertices of the block, as elements of `V`. -/
  vertex : Fin type.card ↪ V

/-- The set of the vertices of a block in `V`. -/
def Block.vertices {V : Type*} (b : Block V) : Finset V :=
  Finset.univ.map b.vertex

/-- The set of the outlets of a block in `V`. -/
def Block.outlets {V : Type*} (b : Block V) : Finset V :=
  b.type.outlets.map b.vertex

variable {V ι : Type*} [DecidableEq V]

/-- The number of edges of a block in `V` from `u` to `v`. -/
def Block.arrows (b : Block V) (u v : V) : ℕ :=
  ∑ i, ∑ j, if b.vertex i = u ∧ b.vertex j = v then b.type.arrows i j else 0

/-- The blocks `B i` in `V` are *glued along a partial matching of their outlets*.  They arise from
disjoint blocks by identifying vertices in pairs, two outlets of different blocks each time: every
common vertex of two blocks is an outlet of both, and no vertex belongs to three blocks.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
def IsGluing (B : ι → Block V) : Prop :=
  (∀ i j, i ≠ j → (B i).vertices ∩ (B j).vertices ⊆ (B i).outlets) ∧
    ∀ i j k, i ≠ j → j ≠ k → k ≠ i → (B i).vertices ∩ (B j).vertices ∩ (B k).vertices = ∅

/-- The graph `Γ'` that results from gluing the blocks `B i` in `V`: its edges are the edges of all
the blocks.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49 -/
def gluedGraph [Fintype ι] (B : ι → Block V) (u v : V) : ℕ :=
  ∑ i, (B i).arrows u v

/-- The directed graph `Γ` is *block-decomposable*: it is obtained from blocks glued along a partial
matching of their outlets, with a connected result `Γ'`, by removing pairs of opposite edges as long
as there are any.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49
Convention: every vertex of `Γ` comes from a block, so a single vertex is not block-decomposable; the graph `Γ` itself need not be connected. -/
def IsBlockDecomposable (Γ : V → V → ℕ) : Prop :=
  ∃ (n : ℕ) (B : Fin n → Block V), IsGluing B ∧ (∀ v, ∃ i, v ∈ (B i).vertices) ∧
    (SimpleGraph.fromRel fun u v => gluedGraph B u v ≠ 0).Connected ∧
    ∀ u v, Γ u v = gluedGraph B u v - gluedGraph B v u

/-- The blocks `B i` in `V` are a *block decomposition* of the quiver on `V` with the skew-symmetric
matrix `M`: they are glued along a partial matching of their outlets, and the quiver results when
opposite edges cancel and edges with the same source and target add up.

See more: fst-skew-symmetric-cluster p.8
Convention: the source also admits single vertices as blocks; these are the elements of `V` that belong to no block `B i`. -/
def IsBlockDecomposition [Fintype ι] (B : ι → Block V) (M : Matrix V V ℤ) : Prop :=
  IsGluing B ∧ M = arrowMatrix (gluedGraph B)

/-- The quiver on `V` with the skew-symmetric matrix `M` is *block-decomposable* in the sense of
Felikson, Shapiro and Tumarkin: it has a block decomposition, in which single vertices are admitted
as blocks and which need not be connected.

See more: fst-skew-symmetric-cluster p.8
Convention: the number of blocks with edges is finite, and the set `V` may be infinite. -/
def IsBlockDecomposableQuiver (M : Matrix V V ℤ) : Prop :=
  ∃ (n : ℕ) (B : Fin n → Block V), IsBlockDecomposition B M

end Published3.Cluster
