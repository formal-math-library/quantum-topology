import Mathlib.Analysis.Complex.Basic
import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.Topology.CWComplex.Classical.TopologicalGraph

open Set Metric Topology Topology.CWComplex

universe u

noncomputable section

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The *valency* of a vertex `v` of a graph: the number of edges incident to `v` counted with
multiplicity, i.e. the number of oriented edges starting at `v`, so that a loop at `v` counts twice;
`⊤` if infinitely many edges meet `v`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
See more: Sikora–Westbury, Confluence theory for graphs, §3.1, unnumbered, prose.
Catalogue: qt-def-vertex-degree. -/
def valency (v : cell C 0) : ℕ∞ :=
  ENat.card {ε : OrientedEdge C // (ε.src : X) = map 0 v ![]}

end Topology.CWComplex

namespace HQFT.Cobordism

variable (W : Cobordism.{u} 1)

/-- The boundary `∂W` of a surface with based boundary: the union of the images of its bases.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-skeleton-of-a-surface-with-based-boundary. -/
def boundary : Set W.W := range W.incl₀ ∪ range W.incl₁

/-- The base points of `∂W`, one on each boundary circle.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-skeleton-of-a-surface-with-based-boundary. -/
def boundaryBasepoints : Set W.W := W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints

/-- A *skeleton* of `W`: a finite graph `Γ ⊆ W` without vertices of valency `0`, each component of
`W \ Γ` an open disc inside `Int W` or a half-open disc `[0, 1) × (0, 1)` meeting `∂W` in
`0 × (0, 1)`, each point of `Γ ∩ ∂W` a 1-valent vertex, and no base point on `Γ`. The empty
surface has the empty skeleton; a nonempty closed surface has no empty skeleton.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-skeleton-of-a-surface-with-based-boundary. -/
structure Skeleton where
  /-- The underlying set of the graph. -/
  carrier : Set W.W
  [cwComplex : CWComplex carrier]
  [isGraph : IsGraph carrier]
  [finite : RelCWComplex.Finite carrier]
  valency_ne_zero : ∀ v : cell carrier 0, valency v ≠ 0
  component : ∀ x ∉ carrier,
    (Disjoint (connectedComponentIn carrierᶜ x) W.boundary ∧
      Nonempty (connectedComponentIn carrierᶜ x ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∨
    ∃ h : connectedComponentIn carrierᶜ x ≃ₜ (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)),
      ∀ p : connectedComponentIn carrierᶜ x, (p : W.W) ∈ W.boundary ↔ (h p : ℝ × ℝ).1 = 0
  boundary_vertex : ∀ x ∈ carrier, x ∈ W.boundary →
    ∃ v : cell carrier 0, map 0 v ![] = x ∧ valency v = 1
  disjoint_basepoints : Disjoint carrier W.boundaryBasepoints

attribute [instance] Skeleton.cwComplex Skeleton.isGraph Skeleton.finite

namespace Skeleton

variable {W} (Γ : W.Skeleton)

/-- A *foot* of a skeleton: a 1-valent vertex lying on `∂W`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-foot-and-leg-of-a-skeleton. -/
def IsFoot (v : cell Γ.carrier 0) : Prop := map 0 v ![] ∈ W.boundary ∧ valency v = 1

/-- An edge of a skeleton is a *leg* if one of its endpoints is a foot.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-foot-and-leg-of-a-skeleton. -/
def IsLeg (e : cell Γ.carrier 1) : Prop := ∃ v, Γ.IsFoot v ∧ map 0 v ![] ∈ cellFrontier 1 e

/-- The *leg* of an edge `e` with `Γ.IsLeg e`: the open subset of `Γ` formed by the open edge and
its foot (its endpoints on `∂W`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-foot-and-leg-of-a-skeleton. -/
def leg (e : cell Γ.carrier 1) : Set W.W := openCell 1 e ∪ (cellFrontier 1 e ∩ W.boundary)

/-- A skeleton is *trivalent* if every vertex in `Int W` has valency `3` and some vertex in `Int W`
is not an endpoint of a leg.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-trivalent-skeleton. -/
structure IsTrivalent : Prop where
  valency_eq : ∀ v : cell Γ.carrier 0, map 0 v ![] ∉ W.boundary → valency v = 3
  exists_interior : ∃ v : cell Γ.carrier 0, map 0 v ![] ∉ W.boundary ∧
    ∀ e, Γ.IsLeg e → map 0 v ![] ∉ cellFrontier 1 e

/-- An *edge chart* of `Γ`: an open embedding `φ : ℂ → Int W` meeting `Γ` on the closed unit disc
exactly in the diameter `[-1, 1]`, which lies in a single open edge.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-biangular-bigon-move-on-a-skeleton. -/
def IsEdgeChart (φ : ℂ → W.W) : Prop :=
  IsOpenEmbedding φ ∧ Disjoint (range φ) W.boundary ∧
    (∃ e : cell Γ.carrier 1, φ '' ((↑) '' Icc (-1 : ℝ) 1) ⊆ openCell 1 e) ∧
    Γ.carrier ∩ φ '' closedBall 0 1 = φ '' ((↑) '' Icc (-1 : ℝ) 1)

/-- The *biangular move* `Γ ↦ Γ'`: in an edge chart, the diameter is replaced by the unit circle,
two parallel arcs with the same endpoints `φ (±1)`, which become two new vertices.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-biangular-bigon-move-on-a-skeleton. -/
def IsBigonMove (Γ' : W.Skeleton) : Prop :=
  ∃ φ : ℂ → W.W, Γ.IsEdgeChart φ ∧ Γ'.carrier = Γ.carrier \ φ '' ball 0 1 ∪ φ '' sphere 0 1 ∧
    vertices Γ'.carrier = insert (φ 1) (insert (φ (-1)) (vertices Γ.carrier))

/-- The *contraction move* `Γ ↦ Γ'` along an edge `e` that is neither a loop nor a leg: a map
`f : W → W`, the identity outside a disc chart around `ē`, collapses `ē` to a point `p` and is
otherwise a bijection onto `W \ {p}`; `Γ'` is the image of `Γ`, with the image vertices.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-contraction-move-on-a-skeleton. -/
def IsContractionMove (Γ' : W.Skeleton) : Prop :=
  ∃ (e : cell Γ.carrier 1) (φ : ℂ → W.W) (f : C(W.W, W.W)) (p : W.W),
    (cellFrontier 1 e).Nontrivial ∧ ¬ Γ.IsLeg e ∧ IsOpenEmbedding φ ∧
    Disjoint (range φ) W.boundary ∧ closedCell 1 e ⊆ φ '' ball 0 1 ∧
    (∀ x ∉ φ '' ball 0 1, f x = x) ∧ Function.Surjective f ∧ f '' closedCell 1 e = {p} ∧
    InjOn f (closedCell 1 e)ᶜ ∧ p ∉ f '' (closedCell 1 e)ᶜ ∧
    Γ'.carrier = f '' Γ.carrier ∧ vertices Γ'.carrier = f '' vertices Γ.carrier

/-- The *loop move* `Γ ↦ Γ'`: in an edge chart, add the circle of radius `1/2` through `φ 0` in the
upper half disc, a loop meeting `Γ` only at the new vertex `φ 0` and bounding a disc in `W \ Γ`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.1, prose.
Catalogue: qt-def-loop-move-on-a-skeleton. -/
def IsLoopMove (Γ' : W.Skeleton) : Prop :=
  ∃ φ : ℂ → W.W, Γ.IsEdgeChart φ ∧ Γ'.carrier = Γ.carrier ∪ φ '' sphere (Complex.I / 2) (1 / 2) ∧
    vertices Γ'.carrier = insert (φ 0) (vertices Γ.carrier)

/-- `Γ` is the *dual skeleton* `Γ_T` of the CW structure `T` on `W`: one vertex in each open 2-cell
and in each open 1-cell of `∂W` and no others, and a bijection `e ↦ e*` from edges of `Γ` to 1-cells
of `T`, the closed edge `e*` meeting the 1-skeleton once, lying in `e` and its adjacent faces, and
having an endpoint in each face adjacent to `e`; and each component of `W \ Γ` (the open star of a
0-cell) containing exactly one 0-cell of `T`. The last clause makes `e*` cross `e` rather than touch
it also when `e` has the same face on both sides: a touching `e*` bounds a component with no 0-cell.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.2, prose.
Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
structure IsDualSkeleton [CWComplex (univ : Set W.W)] : Prop where
  vertex_mem : ∀ v : cell Γ.carrier 0, (∃ Δ : cell (univ : Set W.W) 2, map 0 v ![] ∈ openCell 2 Δ) ∨
    ∃ e : cell (univ : Set W.W) 1, openCell 1 e ⊆ W.boundary ∧ map 0 v ![] ∈ openCell 1 e
  existsUnique_face : ∀ Δ : cell (univ : Set W.W) 2, ∃! v : cell Γ.carrier 0,
    map 0 v ![] ∈ openCell 2 Δ
  existsUnique_boundary : ∀ e : cell (univ : Set W.W) 1, openCell 1 e ⊆ W.boundary →
    ∃! v : cell Γ.carrier 0, map 0 v ![] ∈ openCell 1 e
  dualEdge : ∃ τ : cell Γ.carrier 1 ≃ cell (univ : Set W.W) 1, ∀ ε,
    (∃ x, closedCell 1 ε ∩ (skeleton (univ : Set W.W) 1 : Set W.W) = {x}) ∧
    (closedCell 1 ε ⊆ openCell 1 (τ ε) ∪
      ⋃ (Δ : cell (univ : Set W.W) 2) (_ : openCell 1 (τ ε) ⊆ closedCell 2 Δ), openCell 2 Δ) ∧
    ∀ Δ : cell (univ : Set W.W) 2, openCell 1 (τ ε) ⊆ closedCell 2 Δ →
      (cellFrontier 1 ε ∩ openCell 2 Δ).Nonempty
  existsUnique_vertex : ∀ x ∉ Γ.carrier,
    ∃! v : cell (univ : Set W.W) 0, map 0 v ![] ∈ connectedComponentIn Γ.carrierᶜ x

/-- The CW structure `T` on `W` is the *CW-decomposition `T_Γ` dual to `Γ`*: one 0-cell in each
component `U` of `W \ Γ`, on `U ∩ ∂W` if nonempty and equal to a base point in `U`; a bijection
`e* ↦ e` of 1-cells with edges, `e*` meeting `Γ` once, in `e`, or for a leg `e` inside `∂W` at the
foot; and one non-foot vertex of `Γ` in each open 2-cell.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.2, prose.
Catalogue: qt-con-the-cw-decomposition-t-dual-to-a-skeleton. -/
structure IsDualDecomposition [CWComplex (univ : Set W.W)] : Prop where
  vertex_not_mem : ∀ v : cell (univ : Set W.W) 0, map 0 v ![] ∉ Γ.carrier
  existsUnique_vertex : ∀ x ∉ Γ.carrier,
    ∃! v : cell (univ : Set W.W) 0, map 0 v ![] ∈ connectedComponentIn Γ.carrierᶜ x
  vertex_mem_boundary : ∀ (v : cell (univ : Set W.W) 0) (x : W.W), x ∈ W.boundary →
    x ∈ connectedComponentIn Γ.carrierᶜ (map 0 v ![]) → map 0 v ![] ∈ W.boundary
  vertex_eq_basepoint : ∀ (v : cell (univ : Set W.W) 0) (b : W.W), b ∈ W.boundaryBasepoints →
    b ∈ connectedComponentIn Γ.carrierᶜ (map 0 v ![]) → map 0 v ![] = b
  dualEdge : ∃ τ : cell (univ : Set W.W) 1 ≃ cell Γ.carrier 1, ∀ e,
    ∃ x, closedCell 1 e ∩ Γ.carrier = {x} ∧
      (Γ.IsLeg (τ e) → closedCell 1 e ⊆ W.boundary ∧ x ∈ cellFrontier 1 (τ e)) ∧
      (¬ Γ.IsLeg (τ e) → x ∈ openCell 1 (τ e))
  existsUnique_face : ∀ Δ : cell (univ : Set W.W) 2,
    ∃! v : cell Γ.carrier 0, ¬ Γ.IsFoot v ∧ map 0 v ![] ∈ openCell 2 Δ
  exists_face : ∀ v : cell Γ.carrier 0, ¬ Γ.IsFoot v →
    ∃ Δ : cell (univ : Set W.W) 2, map 0 v ![] ∈ openCell 2 Δ

end Skeleton

end HQFT.Cobordism
