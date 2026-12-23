/-
The decomposed diagram of a surface diagram.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Decomposed diagrams

A surface diagram is a diagram with a region `P` of its surface, whose boundary is made of edges
`A`, which the upper circles miss, and edges `B`, which the lower circles miss.  The region and its
edges describe a decomposing surface, and the decomposed manifold has a diagram on the surface in
which the region is doubled: one copy is glued to the outside along `A`, the other along `B`.

## Main definition

* `FurtherNotions.DecomposedDiagram α β α' β'`: the ways in which the curves `α'`, `β'` are the
  decomposed diagram of a surface diagram with the curves `α`, `β`.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Topology

namespace FurtherNotions

/-- The region `P` of a surface is a closed subsurface with smooth boundary: near every point of its
frontier it is where a smooth function without critical points is not negative. -/
def IsSubsurface {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (P : Set S) : Prop :=
  IsClosed P ∧ ∀ q ∈ frontier P, ∃ φ : S → ℝ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ q ∧
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ q ≠ 0 ∧ ∀ᶠ x in 𝓝 q, x ∈ P ↔ 0 ≤ φ x

/-- The region `P` is a quasi-polygon whose vertices lie on the boundary of the surface, which is
absent, and at each vertex an edge in `A` meets one in `B`: off a compact set the region consists of
finitely many half strips `[0, 1] × [0, ∞)` that run into the ends of the surface, each with one
side in `A`, the other side in `B` and no other point of the edges. -/
def HasCorners {S : Type*} [TopologicalSpace S] (P A B : Set S) : Prop :=
  ∃ V : Set (unitInterval × ℝ≥0 → S), V.Finite ∧
    (∀ v ∈ V, IsClosedEmbedding v ∧ range v ⊆ P ∧ v ⁻¹' A = {p | p.1 = 0} ∧
      v ⁻¹' B = {p | p.1 = 1}) ∧
    IsCompact (closure (P \ ⋃ v ∈ V, range v))

/-- A surface diagram `(Σ, α, β, P)` and an identification of the curves `α'`, `β'` on `Σ'` with its
*decomposed diagram* `D(P) = (Σ', α', β', P_A, P_B, p)`.

The region `P` is bounded by disjoint edges `A` and `B`, one of each at every vertex; the lower
curves miss `B` and the upper ones miss `A`.  The projection `p` from `Σ'` to `Σ` is a local
biholomorphism, one to one over the outside of `P`, and over `P` there are two copies `P_A` and
`P_B`, of which the first keeps only the edges `A` and the second only the edges `B`.  The lower
curves are lifted to the first copy, the upper ones to the second.

See more: juhasz-floer-homology-surface p.17 ; juhasz-floer-homology-surface p.16 ; juhasz-floer-homology-surface p.11
Convention: `Σ` and `Σ'` are the interiors of the source's surfaces, as in a balanced diagram, so the vertices of `P`, all on the boundary of the surface, are absent, its edges are open arcs or circles, near a vertex `P` is a half strip between an edge `A` and an edge `B`, and how `P` runs into the ends of the surface is left free; the curves may be any subsets. -/
structure DecomposedDiagram {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {ι ι' : Type*}
    (α β : ι → Set S) (α' β' : ι' → Set S') where
  /-- The region `P`. -/
  region : Set S
  /-- The edges `A`. -/
  edgeA : Set S
  /-- The edges `B`. -/
  edgeB : Set S
  /-- The copy `P_A` of the region. -/
  copyA : Set S'
  /-- The copy `P_B` of the region. -/
  copyB : Set S'
  /-- The projection `p`. -/
  proj : S' → S
  /-- The region is a closed subsurface. -/
  isSubsurface : IsSubsurface region
  /-- The edges make up its boundary. -/
  frontier_region : frontier region = edgeA ∪ edgeB
  /-- Both sets of edges are closed. -/
  isClosed_edges : IsClosed edgeA ∧ IsClosed edgeB
  /-- They are disjoint. -/
  disjoint_edges : Disjoint edgeA edgeB
  /-- At every vertex an edge `A` meets an edge `B`. -/
  hasCorners : HasCorners region edgeA edgeB
  /-- The lower curves miss the edges `B`. -/
  disjoint_lower : ∀ i, Disjoint (α i) edgeB
  /-- The upper curves miss the edges `A`. -/
  disjoint_upper : ∀ i, Disjoint (β i) edgeA
  /-- The projection is a local biholomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω proj
  /-- It is one to one over the outside of the region. -/
  bijOn_outside : BijOn proj (proj ⁻¹' region)ᶜ regionᶜ
  /-- Over the region there are the two copies. -/
  preimage_region : proj ⁻¹' region = copyA ∪ copyB
  /-- Both copies are closed. -/
  isClosed_copies : IsClosed copyA ∧ IsClosed copyB
  /-- They are disjoint. -/
  disjoint_copies : Disjoint copyA copyB
  /-- The first is the region without the edges `B`. -/
  bijOn_copyA : BijOn proj copyA (region \ edgeB)
  /-- The second is the region without the edges `A`. -/
  bijOn_copyB : BijOn proj copyB (region \ edgeA)
  /-- The lower curves are lifted off the second copy. -/
  range_lower : range α' = range fun i => proj ⁻¹' α i \ copyB
  /-- The upper curves are lifted off the first copy. -/
  range_upper : range β' = range fun i => proj ⁻¹' β i \ copyA

end FurtherNotions
