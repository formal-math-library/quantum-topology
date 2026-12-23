import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible
import Canon.Other.Proofs.Skein.Curves
import Canon.Other.Proofs.TQFT.BHMV.Collar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Pants decompositions, dual spines and their colourings

The bases of conformal blocks of the spaces of a Kauffman bracket TQFT are indexed by colourings
of a trivalent spine of a handlebody, dual to discs bounded by the curves of a pants
decomposition of the boundary surface.

## Main definitions

* `Canon.SimpleDiagram.IsPantsDecomposition D`: a maximal simple primitive diagram on a closed
  surface;
* `Canon.IsMeridianDisc hc γ d`: a disc properly embedded in an open handlebody, bounded by `γ`
  seen through a collar of the boundary;
* `Canon.IsDeformationRetract A`: deformation retraction of a space onto a subset;
* `Canon.EmbeddedTrivalentGraph X`, with `carrier` and duality to discs;
* `Canon.EmbeddedTrivalentGraph.IsEvenAdmissibleColouring`: even `p`-admissible colourings.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A pants decomposition of a closed surface: the surface is a compact Hausdorff manifold of
dimension two without boundary, and the disjoint simple closed curves, none bounding a disc and no
two bounding an annulus, form a maximal such family, so that any further curve disjoint from them
bounds a disc or an annulus with one of them.

-/
def SimpleDiagram.IsPantsDecomposition [CompactSpace F] [T2Space F] [IsManifold I ∞ F]
    [I.Boundaryless] (D : SimpleDiagram I F) : Prop :=
  Module.finrank ℝ E = 2 ∧ D.IsPrimitive ∧
    ∀ γ : SimpleClosedCurve I F, Disjoint γ.range D.support →
      γ.BoundsDisc ∨ ∃ i, γ.CoboundAnnulus (D.component i)

/-- The open unit disc of the plane: the points of Euclidean norm less than `1`.
-/
def openUnitDisc : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- A disc properly embedded in an open handlebody `U` and bounded by the curve `γ` of its boundary
surface, seen through a boundary collar `c`: a smooth closed embedding of the open disc that
meets, above some height, exactly the vertical annulus over `γ`.

-/
def IsMeridianDisc [FiniteDimensional ℝ E] [IsManifold I ∞ F]
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}
    (_hc : IsBoundaryCollar oP oU c) (γ : SimpleClosedCurve I F) (d : openUnitDisc → U) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) ∞ d ∧ (∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) d x)) ∧
    Topology.IsClosedEmbedding d ∧
    ∃ t : openUnitInterval, range d ∩ c '' (univ ×ˢ Ioi t) = c '' (γ.range ×ˢ Ioi t)

end Curves

/-- A subset `A` is a deformation retract of the space: some homotopy starts at the identity and
ends at a map into `A` that fixes the points of `A`.

-/
def IsDeformationRetract {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ H : C(unitInterval × X, X),
    (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ A) ∧ ∀ a ∈ A, H (1, a) = a

/-- A trivalent graph embedded in a space: finitely many vertices and edges, each edge being
either an arc between two, possibly equal, vertices or a circle free of vertices; three ends of
edges meet at each vertex, and the graph has no other double points.

-/
structure EmbeddedTrivalentGraph (X : Type*) [TopologicalSpace X] where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The positions of the vertices. -/
  vertex : Fin numVertices → X
  /-- The edges as parametrised paths. -/
  edge : Fin numEdges → C(unitInterval, X)
  /-- The two end vertices of an edge; `none` for a circle. -/
  ends : Fin numEdges → Option (Fin numVertices × Fin numVertices)
  vertex_injective : Function.Injective vertex
  edge_ends : ∀ e u v, ends e = some (u, v) → edge e 0 = vertex u ∧ edge e 1 = vertex v
  edge_closed : ∀ e, ends e = none → edge e 0 = edge e 1
  injective : ∀ e e' s s', s ≠ 1 → (s = 0 → ends e = none) → s' ≠ 1 →
    (s' = 0 → ends e' = none) → edge e s = edge e' s' → e = e' ∧ s = s'
  vertex_notMem : ∀ e s v, s ≠ 1 → (s = 0 → ends e = none) → edge e s ≠ vertex v
  trivalent : ∀ v : Fin numVertices, Nat.card
    {h : Fin numEdges × Bool //
      (ends h.1).map (fun p => bif h.2 then p.2 else p.1) = some v} = 3

namespace EmbeddedTrivalentGraph

variable {X : Type*} [TopologicalSpace X] (Γ : EmbeddedTrivalentGraph X)

/-- The vertex at an end of an edge, the second end for `true`; `none` for a circle. -/
def endVertex (h : Fin Γ.numEdges × Bool) : Option (Fin Γ.numVertices) :=
  (Γ.ends h.1).map fun p => bif h.2 then p.2 else p.1

/-- The subset of the space covered by the graph: its vertices and all points of its edges.
-/
def carrier : Set X := range Γ.vertex ∪ ⋃ e, range (Γ.edge e)

/-- The graph is dual to the discs: under the bijection `φ` the edge of the `i`-th disc meets
this disc in exactly one point and meets no other disc.
-/
def IsDualTo {n : ℕ} (d : Fin n → openUnitDisc → X) (φ : Fin n ≃ Fin Γ.numEdges) : Prop :=
  (∀ i, ∃! x, x ∈ range (Γ.edge (φ i)) ∩ range (d i)) ∧
    ∀ i j, i ≠ j → Disjoint (range (Γ.edge (φ i))) (range (d j))

end EmbeddedTrivalentGraph

/-- An even `p`-admissible colouring of a trivalent spine of a closed surface: `p ≥ 3` is odd,
the colours of the edges are even numbers between `0` and `p - 2`, and the three colours at every
vertex form an admissible triple at level `p`.

-/
def EmbeddedTrivalentGraph.IsEvenAdmissibleColouring {X : Type*} [TopologicalSpace X]
    (Γ : EmbeddedTrivalentGraph X) (p : ℕ) (σ : Fin Γ.numEdges → ℕ) : Prop :=
  (3 ≤ p ∧ Odd p) ∧ (∀ e, Even (σ e) ∧ σ e ≤ p - 2) ∧
    ∀ (v : Fin Γ.numVertices) (h : Fin 3 → Fin Γ.numEdges × Bool), Function.Injective h →
      (∀ k, Γ.endVertex (h k) = some v) →
      IsAdmissibleTriple p (σ (h 0).1) (σ (h 1).1) (σ (h 2).1)

end Canon
