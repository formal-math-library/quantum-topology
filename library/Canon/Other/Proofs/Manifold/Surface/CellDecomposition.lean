import Canon.Other.Proofs.Manifold.Surface.PolygonGluing
import Canon.Other.Proofs.Manifold.SurfaceOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cell decompositions of closed oriented surfaces

A PLCW decomposition of a closed oriented surface: a gluing of polygons realised in the surface by
characteristic maps. Edges may be loops and the sides of one polygon may be glued to one another.
-/

open Set Metric

noncomputable section

namespace Canon

/-- The point at parameter `t` of side number `i` of the standard polygon with `n` sides, the
closed unit disc with its boundary circle divided into `n` equal arcs, listed anticlockwise. -/
def polygonSidePoint (n i : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * ((i + t) / n) : ℝ) * Complex.I)

variable {S : Type*} [TopologicalSpace S]

/-- A PLCW decomposition of an oriented closed surface: a gluing of polygons, distinct points for
its vertices, an arc or loop for each edge and for each polygon a map of the closed disc which is a
positive embedding of the open disc and runs along the side edges on the boundary, so that the
vertices, open edges and open polygons cut the surface into disjoint pieces.


-/
structure CellDecomposition (o : SurfaceOrientation S) where
  /-- `S` is a closed surface, so that it is the space glued from the polygons. -/
  isClosedSurface : IsClosedTopologicalManifold 2 S
  /-- The combinatorial gluing. -/
  gluing : PolygonGluing
  /-- The vertices. -/
  vertex : gluing.Vertex → S
  /-- The edges, parametrised by `[0, 1]` along their orientations. -/
  edge : gluing.Edge → ℝ → S
  /-- The characteristic maps of the 2-cells, on the closed unit disc. -/
  face : gluing.Face → ℂ → S
  /-- The vertices are distinct. -/
  vertex_injective : Function.Injective vertex
  /-- The edges are continuous. -/
  continuousOn_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  /-- An edge starts at its origin. -/
  edge_zero : ∀ e, edge e 0 = vertex (gluing.origin (e, true))
  /-- An edge ends at the origin of the reversed edge. -/
  edge_one : ∀ e, edge e 1 = vertex (gluing.origin (e, false))
  /-- An edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (edge e) (Ioo 0 1)
  /-- The characteristic maps are continuous on the closed disc. -/
  continuousOn_face : ∀ p, ContinuousOn (face p) (closedBall 0 1)
  /-- They are injective on the open disc. -/
  face_injOn : ∀ p, InjOn (face p) (ball 0 1)
  /-- They preserve orientation on the open disc. -/
  face_positive : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (face p) z
  /-- On the boundary they run along the sides, anticlockwise. -/
  face_side : ∀ p (i : Fin (gluing.numSides p)), ∀ t ∈ Icc (0 : ℝ) 1,
    face p (polygonSidePoint (gluing.numSides p) i t) =
      edge (gluing.side ⟨p, i⟩).1 (cond (gluing.side ⟨p, i⟩).2 t (1 - t))
  /-- Every point lies in a cell. -/
  covers : ∀ x, x ∈ range vertex ∪ (⋃ e, edge e '' Ioo 0 1) ∪ ⋃ p, face p '' ball 0 1
  /-- No vertex lies on an open edge. -/
  vertex_notMem_edge : ∀ v e, vertex v ∉ edge e '' Ioo 0 1
  /-- No vertex lies in an open 2-cell. -/
  vertex_notMem_face : ∀ v p, vertex v ∉ face p '' ball 0 1
  /-- Two open edges are disjoint. -/
  edge_disjoint : ∀ e e', e ≠ e' → Disjoint (edge e '' Ioo 0 1) (edge e' '' Ioo 0 1)
  /-- An open edge and an open 2-cell are disjoint. -/
  edge_disjoint_face : ∀ e p, Disjoint (edge e '' Ioo 0 1) (face p '' ball 0 1)
  /-- Two open 2-cells are disjoint. -/
  face_disjoint : ∀ p p', p ≠ p' → Disjoint (face p '' ball 0 1) (face p' '' ball 0 1)

/-- The complement of the vertices of a cell decomposition, the punctured surface.

-/
def CellDecomposition.punctured {o : SurfaceOrientation S} (Δ : CellDecomposition o) : Set S :=
  (range Δ.vertex)ᶜ

end Canon
