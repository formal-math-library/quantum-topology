import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.CWComplex.Classical.Graph
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.Homotopy.Contractible

open Set

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- A *graph* is a 1-dimensional CW complex: a CW complex with no cells of dimension `≥ 2`. Its
vertices are the 0-cells `cell C 0` and its edges the open 1-cells `openCell 1 e`; the two
endpoints of an edge may coincide. No finiteness or local finiteness is imposed; a *finite graph*
is `[IsGraph C] [Topology.RelCWComplex.Finite C]`. The empty complex in a Hausdorff space is a
graph.

The ambient space `X` is Hausdorff (the field `t2Space`). Mathlib's `CWComplex` does not ask
this, and without it the indiscrete two-point space with two 0-cells and no edge would be a graph,
and a tree. Hatcher's graph is built from a discrete set and closed intervals; May
(Concise Course, Ch. 4, §1, p. 35) also gives a definition of graphs. The Hausdorff clause is
ours and appears in neither definition.

See more: Kapovich, Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044, Definition
2.1; May, A Concise Course in Algebraic Topology, Ch. 4 §1.
Catalogue: ht-def-graph. -/
class IsGraph : Prop where
  /-- The ambient space `X` is Hausdorff. -/
  [t2Space : T2Space X]
  /-- There are no cells of dimension `n ≥ 2`. -/
  isEmpty_cell : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell C n)

/-- The *weak topology* on a graph `C` (`[IsGraph C]`) with respect to its closed edges: a set is
open iff its intersection with every closed edge `ēα = closedCell 1 e` is open in `ēα`, and every
set of vertices is open in the discrete vertex set `X⁰`. It is the topology coinduced from the
disjoint union `X⁰ ⊔ ⨆α ēα` (vertices as the points `closedCell 0 v`). Only graphs are in scope.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §1.
Catalogue: ht-def-weak-topology. -/
@[instance_reducible, nolint unusedArguments]
def weakTopology [IsGraph C] : TopologicalSpace C :=
  (⨆ v : cell C 0,
      TopologicalSpace.coinduced (Set.inclusion (closedCell_subset_complex 0 v)) inferInstance) ⊔
    ⨆ e : cell C 1,
      TopologicalSpace.coinduced (Set.inclusion (closedCell_subset_complex 1 e)) inferInstance

/-- A *tree* is a contractible graph. Contractible spaces are nonempty, so the empty graph is not
a tree.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2, Definition and first Lemma; §4,
Corollary.
Catalogue: ht-def-tree-graph-theory. -/
structure IsTree : Prop where
  /-- A tree is a graph. -/
  isGraph : IsGraph C
  /-- A tree is contractible. -/
  contractibleSpace : ContractibleSpace C

variable {C}

/-- A subgraph `T` of a graph `C` is a *tree in `C`* if it is contractible. The ambient `C` is
required to be a graph (`[IsGraph C]`); then `T`, having no cells of dimension `≥ 2` either, is a
graph, so this is `IsTree` for `T` with its induced CW structure.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2, Definition and first Lemma; §4,
Corollary.
Catalogue: ht-def-tree-graph-theory. -/
@[nolint unusedArguments]
def _root_.Topology.RelCWComplex.Subcomplex.IsTree [IsGraph C] (T : Subcomplex C) : Prop :=
  ContractibleSpace (T : Set X)

/-- A *maximal tree* in a graph `C` (`[IsGraph C]`) is a contractible subgraph containing every
vertex of `C`. A disconnected graph has none.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2, second Lemma; Friedl, Algebraic
topology I-VI.
Catalogue: ht-def-maximal-tree. -/
structure _root_.Topology.RelCWComplex.Subcomplex.IsMaximalTree [IsGraph C] (T : Subcomplex C) :
    Prop where
  /-- `T` is a tree. -/
  isTree : T.IsTree
  /-- `T` contains every vertex of `C`. -/
  I_zero : T.I 0 = univ

/-- A path `δ` *traverses the edge `e` monotonically*: it carries the open interval `(0, 1)` onto
the open edge `openCell 1 e`, and the edge coordinate `(map 1 e).symm (δ s)` is strictly increasing
(`up = true`) or strictly decreasing (`up = false`) on `(0, 1)`. For a loop edge the orientation
`up` is what distinguishes the two directions of traversal.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2.
Catalogue: ht-def-edge-path-graph-theory. -/
def TraversesEdge {x y : X} (δ : Path x y) (e : cell C 1) (up : Bool) : Prop :=
  δ '' Ioo 0 1 = openCell 1 e ∧
    if up then StrictMonoOn (fun s ↦ (map 1 e).symm (δ s) 0) (Ioo 0 1)
    else StrictAntiOn (fun s ↦ (map 1 e).symm (δ s) 0) (Ioo 0 1)

variable (C) in
/-- An *edgepath* from `x` to `z` in `C`: a finite sequence of paths, each traversing a single edge
monotonically, the end of each being the start of the next. The empty edgepath sits at a vertex.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2.
Catalogue: ht-def-edge-path-graph-theory. -/
inductive Edgepath : X → X → Type _
  /-- The empty edgepath at a vertex `x`. -/
  | nil (x : X) (hx : x ∈ ⋃ v : cell C 0, closedCell 0 v) : Edgepath x x
  /-- Traverse the edge `e` along `δ`, then follow `p`. -/
  | cons {x y z : X} (δ : Path x y) (e : cell C 1) (up : Bool) (h : TraversesEdge δ e up)
      (p : Edgepath y z) : Edgepath x z

namespace Edgepath

/-- The path underlying an edgepath: the composite `δ₁ · δ₂ · ⋯ · δₖ` of its edge traversals,
⸢first `δ₁`⸣, and the constant path for the empty edgepath.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2.
Catalogue: ht-def-edge-path-graph-theory. -/
noncomputable def toPath : {x y : X} → Edgepath C x y → Path x y
  | _, _, nil x _ => Path.refl x
  | _, _, cons δ _ _ _ (nil _ _) => δ
  | _, _, cons δ _ _ _ (cons δ' e' u' h' p) => δ.trans (cons δ' e' u' h' p).toPath

/-- The sequence of oriented edges crossed by an edgepath.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2.
Catalogue: ht-def-edge-path-graph-theory. -/
def steps : {x y : X} → Edgepath C x y → List (cell C 1 × Bool)
  | _, _, nil _ _ => []
  | _, _, cons _ e up _ p => (e, up) :: p.steps

/-- An edgepath is *nonbacktracking* if it never crosses an edge and then immediately crosses the
same edge in the opposite direction.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §2.
Catalogue: ht-def-edge-path-graph-theory. -/
def IsNonbacktracking {x y : X} (p : Edgepath C x y) : Prop :=
  p.steps.IsChain fun a b ↦ ¬(a.1 = b.1 ∧ a.2 ≠ b.2)

end Edgepath

/-- The standard traversal of the edge `e`, `t ↦ Φₑ(2t - 1)`, from the endpoint `Φₑ(-1)` to the
endpoint `Φₑ(1)` of its characteristic map `Φₑ = map 1 e`.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §3, proof of Theorem, and §4, Corollary.
Catalogue: ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
noncomputable def edgeTraversal (e : cell C 1) : Path (map 1 e (-1)) (map 1 e 1) where
  toFun t := map 1 e fun _ ↦ 2 * (t : ℝ) - 1
  continuous_toFun := (RelCWComplex.continuousOn (C := C) 1 e).comp_continuous (by fun_prop)
    fun t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun _ ↦ abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  source' := by congr 1; ext; norm_num
  target' := by congr 1; ext; norm_num

/-- The loop `fα` of an edge `e` of a graph `C` relative to a maximal tree `T` and a basepoint
`x₀ ∈ T`, as an element of `π₁(C, x₀)` (the vertex group of `x₀` in the fundamental groupoid of the
subspace `C`, ⸢first then second⸣): go from `x₀` to the initial endpoint of `e` inside `T`, cross
`e` in the direction `up`, and return to `x₀` inside `T`, all as paths in `C`. The paths in `T` are
chosen by `PathConnectedSpace.somePath`. Hatcher takes `e` outside `T`; for `e` in `T` the same
recipe gives the identity.

See more: May, A Concise Course in Algebraic Topology, Ch. 4 §3, proof of Theorem, and §4, Corollary.
Catalogue: ht-con-loop-f-associated-to-an-edge-outside-a-maximal-tree. -/
noncomputable def edgeLoop [T2Space X] [IsGraph C] {T : Subcomplex C} (hT : T.IsMaximalTree)
    {x₀ : X} (hx₀ : x₀ ∈ T) (e : cell C 1) (up : Bool) :
    FundamentalGroupoid.mk (⟨x₀, T.subset_complex hx₀⟩ : C) ⟶
      FundamentalGroupoid.mk (⟨x₀, T.subset_complex hx₀⟩ : C) :=
  haveI : ContractibleSpace (T : Set X) := hT.isTree
  have hfr : cellFrontier 1 e ⊆ T := by
    obtain ⟨u, w, h⟩ := exists_cellFrontier_one_eq e
    rw [h]
    exact union_subset
      (RelCWComplex.Subcomplex.closedCell_subset_of_mem T (by simp only [hT.I_zero, mem_univ]))
      (RelCWComplex.Subcomplex.closedCell_subset_of_mem T (by simp only [hT.I_zero, mem_univ]))
  have ha : map 1 e (-1) ∈ T := hfr (by rw [cellFrontier_one_eq]; exact ⟨-1, Or.inl rfl, rfl⟩)
  have hb : map 1 e 1 ∈ T := hfr (by rw [cellFrontier_one_eq]; exact ⟨1, Or.inr rfl, rfl⟩)
  let inT : (a b : X) → (ha : a ∈ T) → (hb : b ∈ T) →
      Path (⟨a, T.subset_complex ha⟩ : C) ⟨b, T.subset_complex hb⟩ := fun a b ha hb ↦
    (PathConnectedSpace.somePath (⟨a, ha⟩ : (T : Set X)) ⟨b, hb⟩).map
      (continuous_inclusion T.subset_complex)
  let edgeC : Path (⟨map 1 e (-1), T.subset_complex ha⟩ : C) ⟨map 1 e 1, T.subset_complex hb⟩ :=
    { toFun t := ⟨edgeTraversal e t, closedCell_subset_complex 1 e
        ⟨_, by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          exact fun _ ↦ abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩⟩
      continuous_toFun := (edgeTraversal e).continuous.subtype_mk _
      source' := Subtype.ext (edgeTraversal e).source
      target' := Subtype.ext (edgeTraversal e).target }
  bif up then
    FundamentalGroupoid.fromPath (.mk ((inT x₀ _ hx₀ ha).trans (edgeC.trans (inT _ x₀ hb hx₀))))
  else
    FundamentalGroupoid.fromPath (.mk ((inT x₀ _ hx₀ hb).trans
      (edgeC.symm.trans (inT _ x₀ ha hx₀))))

/-- The vertices of height `≤ n` relative to a base vertex `v₀`: those joined to `v₀` by a chain of
at most `n` edges. These are the vertex sets of Hatcher's subtrees `Y₀ = {v₀} ⊂ Y₁ ⊂ ⋯`, where
`Yₙ₊₁` adds the closed edges having an endpoint in `Yₙ`.

Original citation: Hatcher, Algebraic Topology, §1.A.
See more: Kapovich, A note on properly discontinuous actions, arXiv:2301.05325.
Catalogue: ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
def heightLE (v₀ : cell C 0) : ℕ → Set (cell C 0)
  | 0 => {v₀}
  | n + 1 => heightLE v₀ n ∪ {v | ∃ u ∈ heightLE v₀ n, (OneSkeletonGraph C).Adj u v}

/-- The height of a point `x` of `X` at a vertex, relative to the base vertex `v₀`, valued in
`ℕ∞`: the least `n` such that `x` is a vertex of `Yₙ` (`x ∈ closedCell 0 v` for some
`v ∈ heightLE v₀ n`), and `⊤` when there is none. This is the auxiliary vertex height used by
`height`. The value `⊤` is taken at every point that is not a vertex reachable from `v₀`: at the
points of open edges, and at the vertices that no chain of edges joins to `v₀`. Height `0` is
taken exactly at the point of `v₀`. Not claimed here: that every vertex of a tree is reached.

Original citation: Hatcher, Algebraic Topology, §1.A.
See more: Kapovich, A note on properly discontinuous actions, arXiv:2301.05325.
Catalogue: ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
noncomputable def vertexHeight (v₀ : cell C 0) (x : X) : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' {n | ∃ v ∈ heightLE v₀ n, x ∈ closedCell 0 v})

open Classical in
/-- The *height function* `h : C → ℝ` of a tree `C` relative to a base vertex `v₀`: a vertex of
`Yₙ − Yₙ₋₁` has height `n` (`vertexHeight`), and on an open edge `openCell 1 e` with edge
coordinate `t = (map 1 e).symm x 0 ∈ (-1, 1)` the value interpolates affinely between the heights
of the endpoints `Φₑ(-1)` and `Φₑ(1)`, so `h` is monotone along each edge. The tree hypothesis
`hC` is Hatcher's (through `IsGraph` it makes `X` Hausdorff); it guarantees, by Hatcher (not proved
here), that every vertex lies in some `Yₙ`. The vertex heights are read through `ENat.toNat`, which
sends `⊤` to `0`; that value is met only at a vertex not reached from `v₀`, which a tree has none
of by Hatcher (not proved here).

Original citation: Hatcher, Algebraic Topology, §1.A.
See more: Kapovich, A note on properly discontinuous actions, arXiv:2301.05325.
Catalogue: ht-con-height-function-on-a-tree-relative-to-a-base-vertex. -/
@[nolint unusedArguments]
noncomputable def height (_hC : IsTree C) (v₀ : cell C 0) (x : C) : ℝ :=
  if h : ∃ e : cell C 1, (x : X) ∈ openCell 1 e then
    (1 - (map 1 h.choose).symm x 0) / 2 * (vertexHeight v₀ (map 1 h.choose (-1))).toNat +
      (1 + (map 1 h.choose).symm x 0) / 2 * (vertexHeight v₀ (map 1 h.choose 1)).toNat
  else (vertexHeight v₀ x).toNat

end Topology.CWComplex
