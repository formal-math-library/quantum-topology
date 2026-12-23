import Canon.RingTheory.ClusterAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Sigma

namespace ClusterAlgebra

/-- The six blocks of FST Figure 30: types I, II, IIIa, IIIb, IV and V.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
inductive BlockType
  | one | two | threeA | threeB | four | five
  deriving DecidableEq

namespace BlockType

/-- The number of vertices of a block: 2, 3, 3, 3, 4 and 5.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def card : BlockType → ℕ
  | one => 2 | two => 3 | threeA => 3 | threeB => 3 | four => 4 | five => 5

/-- The number of outlets of a block: 2, 3, 1, 1, 2 and 1. The outlets are the vertices
`0, …, numOutlets - 1`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def numOutlets : BlockType → ℕ
  | one => 2 | two => 3 | threeA => 1 | threeB => 1 | four => 2 | five => 1

/-- The arrows of a block, as pairs of vertex labels. I is one arrow. II is an oriented triangle.
IIIa has two arrows out of its outlet, and IIIb has two arrows into it. IV is two oriented
triangles sharing the arrow `0 → 1` between its outlets. V is four oriented triangles
`0 → x → y → 0`, with `x ∈ {1, 2}` and `y ∈ {3, 4}`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def edges : BlockType → List (ℕ × ℕ)
  | one => [(0, 1)]
  | two => [(0, 1), (1, 2), (2, 0)]
  | threeA => [(0, 1), (0, 2)]
  | threeB => [(1, 0), (2, 0)]
  | four => [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)]
  | five => [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (4, 0)]

/-- The number of arrows `i → j` of a block (0 or 1), on vertex labels.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def arrows (t : BlockType) (i j : ℕ) : ℕ := if (i, j) ∈ t.edges then 1 else 0

end BlockType

/-- A quiver is a block if, after relabelling its vertices, it is one of the block types
(cf. the blocks of Figure 30).
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def IsBlock {V : Type*} (Q : Matrix V V ℕ) : Prop :=
  ∃ (t : BlockType) (e : V ≃ Fin t.card), ∀ v w, Q v w = t.arrows (e v) (e w)

/-- Gluing data for finitely many disjoint blocks onto a vertex set `V`. The map `glue` is onto `V`.
It identifies vertices only in pairs, and a pair is always two outlets of different blocks. So the
pairs it identifies form a partial matching of the outlets, with no outlet matched to itself or to
an outlet of its own block.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
structure BlockGluing (V : Type*) where
  /-- The number of blocks. -/
  n : ℕ
  /-- The type of each block. -/
  type : Fin n → BlockType
  /-- Where each vertex of the disjoint union of the blocks goes. -/
  glue : (Σ b : Fin n, Fin (type b).card) → V
  surjective : Function.Surjective glue
  /-- Only outlets of distinct blocks are identified. -/
  outlet_of_glue : ∀ w w', glue w = glue w' → w ≠ w' →
    w.1 ≠ w'.1 ∧ (w.2 : ℕ) < (type w.1).numOutlets ∧ (w'.2 : ℕ) < (type w'.1).numOutlets
  /-- At most two vertices are identified at a time. -/
  fiber_le_two : ∀ w₁ w₂ w₃, glue w₁ = glue w₂ → glue w₁ = glue w₃ →
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃

/-- The glued quiver `Γ′`. The number of arrows `v → v'` is the number of block arrows whose
endpoints are glued to `v` and `v'`. Opposite arrows are not cancelled at this stage.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def BlockGluing.glued {V : Type*} [DecidableEq V] (g : BlockGluing V) : Matrix V V ℕ :=
  Matrix.of fun v v' => ∑ w, ∑ w', if g.glue w = v ∧ g.glue w' = v' ∧ w.1 = w'.1 then
    (g.type w.1).arrows w.2 w'.2 else 0

/-- A quiver `Γ` is block-decomposable if some gluing of blocks gives a connected `Γ′` and `Γ` is
`Γ′` with every pair of opposite arrows removed, so that `Γ v v' = Γ′ v v' - Γ′ v' v` (truncated).
The truncated difference follows the print (Definition 13.1, p. 49).
Connectedness is Mathlib's, so it requires a vertex: the empty quiver (a gluing of no blocks) is
therefore not block-decomposable. The one-vertex quiver is not block-decomposable either, and
this by the letter of the definition itself, here as in print: every block has at least two
vertices, so a gluing of at least one block has at least two vertices. FST's Theorem 13.3 would
need the one-vertex quiver (type A₁).
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 13.1.
Catalogue: qt-def-block-and-block-decomposable-graph. -/
def IsBlockDecomposable {V : Type*} [DecidableEq V] (Γ : Matrix V V ℕ) : Prop :=
  ∃ g : BlockGluing V, (SimpleGraph.fromRel fun v v' => 0 < g.glued v v').Connected ∧
    ∀ v v', Γ v v' = g.glued v v' - g.glued v' v

/-- The (square) direct product `Q □ Q'` of two alternating quivers (Chapoton). A quiver is given
by a graph and a 2-colouring. The vertex `(i, j)` has parity `c i ≠ d j`. The arrows of each copy
`Q × {j}` leave the vertices of parity `false`, and those of each copy `{i} × Q'` leave the vertices
of parity `true`, so every square `{i, i'} × {j, j'}` is an oriented 4-cycle.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Remark 12.9.
Catalogue: qt-con-direct-product-of-dynkin-quivers-chapoton-construction. -/
def squareProduct {I J : Type*} [DecidableEq I] [DecidableEq J] {G : SimpleGraph I}
    {H : SimpleGraph J} [DecidableRel G.Adj] [DecidableRel H.Adj] (c : G.Coloring Bool)
    (d : H.Coloring Bool) : Matrix (I × J) (I × J) ℕ :=
  Matrix.of fun x y =>
    if (x.2 = y.2 ∧ G.Adj x.1 y.1 ∧ c x.1 = d x.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2 ∧ c x.1 ≠ d x.2)
    then 1 else 0

/-- The diagram `Γ(n₁, n₂)` of FST Figure 27 (the once-punctured annulus). Its vertices are
`a₁, …, a_{n₁}` (labels `0, …, n₁ - 1`), `b₀, …, b_{n₂+1}` (labels `n₁ + j`) and `b'₀` (the last
label). It has a double arrow `a_{n₁} ⇒ b_{n₂+1}` and the oriented triangles
`a_{n₁} → b_{n₂+1} → a_{n₁-1} → a_{n₁}` (when `n₁ ≥ 2`) and `a_{n₁} → b_{n₂+1} → b_{n₂} → a_{n₁}`.
The remaining edges form the chain `a₁ → ⋯ → a_{n₁-1}`, the chain `b_{n₂} → ⋯ → b₁` and the fork
`b₀ ← b₁ → b'₀`. The source leaves their orientation free, and this choice fixes one.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Figure 27, p. 44.
Catalogue: qt-con-diagrams-n1-n2-and-n1-n2-n3. -/
def puncturedAnnulusDiagram (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    Matrix (Fin (n₁ + n₂ + 3)) (Fin (n₁ + n₂ + 3)) ℕ :=
  Matrix.of fun x y =>
    if x.val + 1 = n₁ ∧ y.val = n₁ + n₂ + 1 then 2 else
    if (x.val + 1 = y.val ∧ y.val < n₁) ∨ (x.val = n₁ + n₂ + 1 ∧ y.val + 2 = n₁) ∨
      (x.val = n₁ + n₂ ∧ y.val + 1 = n₁) ∨ (x.val = y.val + 1 ∧ n₁ < y.val ∧ y.val ≤ n₁ + n₂) ∨
      (x.val = n₁ + 1 ∧ (y.val = n₁ ∨ y.val = n₁ + n₂ + 2)) then 1 else 0

/-- The diagram `Γ(n₁, n₂, n₃)` of FST Figure 27 (the pair of pants). Its vertices are
`a₁, …, a_{n₁}` (labels `k - 1`), `b₀, …, b_{n₂+2}` (labels `n₁ + j`) and `c₁, …, c_{n₃}` (labels
`n₁ + n₂ + 2 + k`). It has double arrows `a_{n₁} ⇒ b_{n₂+2}` and `c_{n₃} ⇒ b₀`, each the base of
two oriented triangles: one with `a_{n₁-1}` (resp. `c_{n₃-1}`), present when `n₁ ≥ 2` (resp.
`n₃ ≥ 2`), and one with `b_{n₂+1}` (resp. `b₁`). The remaining edges form the chains
`a₁ → ⋯ → a_{n₁-1}`, `b_{n₂+1} → ⋯ → b₁` and `c₁ → ⋯ → c_{n₃-1}`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Figure 27, p. 44.
Catalogue: qt-con-diagrams-n1-n2-and-n1-n2-n3. -/
def pantsDiagram (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃] :
    Matrix (Fin (n₁ + n₂ + n₃ + 3)) (Fin (n₁ + n₂ + n₃ + 3)) ℕ :=
  Matrix.of fun x y =>
    if (x.val + 1 = n₁ ∧ y.val = n₁ + n₂ + 2) ∨ (x.val + 1 = n₁ + n₂ + n₃ + 3 ∧ y.val = n₁) then 2
    else if (x.val + 1 = y.val ∧ y.val < n₁) ∨ (x.val = n₁ + n₂ + 2 ∧ y.val + 2 = n₁) ∨
      (x.val = n₁ + n₂ + 1 ∧ y.val + 1 = n₁) ∨
      (x.val = y.val + 1 ∧ n₁ < y.val ∧ y.val ≤ n₁ + n₂ + 1) ∨
      (x.val = n₁ ∧ y.val = n₁ + 1) ∨ (x.val = n₁ + 1 ∧ y.val + 1 = n₁ + n₂ + n₃ + 3) ∨
      (x.val = n₁ ∧ n₁ + n₂ + 3 ≤ y.val ∧ y.val + 2 = n₁ + n₂ + n₃ + 3) ∨
      (x.val + 1 = y.val ∧ n₁ + n₂ + 3 ≤ x.val) then 1 else 0

end ClusterAlgebra
