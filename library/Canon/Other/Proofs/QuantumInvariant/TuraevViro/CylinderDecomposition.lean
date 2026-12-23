import Canon.Other.Proofs.Manifold.Surface.CellDecomposition
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CellEvaluation
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CylinderWords
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cell decompositions of a cylinder over a surface

A cell decomposition of the product of a surface with `[0, 1]` that is one given decomposition at
the bottom and another at the top: the interior cells with their incidences, and maps of the
interval, the disc and the ball that cut the product into disjoint open cells, with on the sphere
of each 3-cell the discs of its boundary polygons, glued as its flattening says.
-/

open Set Metric

noncomputable section

namespace Canon.TuraevViro

universe t s

namespace SphereFlattening

variable {κ : Type t} {O : Type s} {word : O → List (TangleEnd κ)}

/-- The sides that the free ends come from: the place of the polygon in the order in which the
polygons were put in, and the number of the side in it. -/
def freeSides : ∀ {L : List (TangleEnd κ)}, SphereFlattening word L → List (ℕ × ℕ)
  | _, .empty => []
  | _, .polygon l _ N o n =>
    N.freeSides.take l.length ++
      (List.range (word o).length).map (fun j => (N.polygons.length, (j + n) % (word o).length)) ++
      N.freeSides.drop l.length
  | _, .glue l _ _ N => N.freeSides.take l.length ++ N.freeSides.drop (l.length + 2)

/-- The pairs of sides that are glued. -/
def gluedSides : ∀ {L : List (TangleEnd κ)}, SphereFlattening word L → List ((ℕ × ℕ) × (ℕ × ℕ))
  | _, .empty => []
  | _, .polygon _ _ N _ _ => N.gluedSides
  | _, .glue l _ _ N =>
    N.gluedSides ++
      ((N.freeSides.drop l.length).take 1).zip (N.freeSides.drop (l.length + 1))

end SphereFlattening

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- A PLCW decomposition of the cylinder `S × [0, 1]` that is `Δ` at the bottom and `Δ'` at the
top: interior cells, each 2-cell with the word of its sides and each 3-cell with a flattening of
its boundary seen from inside, each oriented 2-cell in one of these boundaries once; and maps of
the interval, the disc and the ball for them, which with the two given decompositions cut the
product into disjoint open cells, and for each 3-cell the discs on the boundary sphere of its
polygons, glued as the flattening says, on which its map restricts to the maps of the 2-cells.


-/
structure CylinderDecomposition (Δ Δ' : CellDecomposition o) where
  /-- The interior 2-cells, each with a chosen orientation. -/
  InnerFace : Type
  /-- The interior edges, each with a chosen orientation. -/
  InnerEdge : Type
  /-- The interior vertices. -/
  InnerVertex : Type
  /-- The 3-cells. -/
  Cell : Type
  [fintypeFace : Fintype InnerFace]
  [fintypeEdge : Fintype InnerEdge]
  [fintypeVertex : Fintype InnerVertex]
  [fintypeCell : Fintype Cell]
  [decEqEdge : DecidableEq InnerEdge]
  /-- The oriented edges around an interior 2-cell, in the order of its orientation. -/
  innerSides : InnerFace → List (TangleEnd ((InnerEdge ⊕ Δ.gluing.Edge) ⊕ Δ'.gluing.Edge))
  /-- The boundary of each 3-cell, flattened. -/
  boundary : Cell → SphereFlattening (boundaryWord Δ.gluing Δ'.gluing innerSides) []
  /-- Each oriented 2-cell lies in the boundary of exactly one 3-cell, exactly once. -/
  existsUnique_boundary : ∀ x : (Δ.gluing.Face ⊕ InnerFace) ⊕ (InnerFace ⊕ Δ'.gluing.Face),
    ∃! c : Σ F : Cell, Fin (boundary F).polygons.length, (boundary c.1).polygons[c.2] = x
  /-- The interior vertices. -/
  vertex : InnerVertex → S × ℝ
  /-- The interior edges. -/
  edge : InnerEdge → ℝ → S × ℝ
  /-- The interior 2-cells, on the closed unit disc. -/
  face : InnerFace → ℂ → S × ℝ
  /-- The 3-cells, on the closed unit ball. -/
  cell : Cell → EuclideanSpace ℝ (Fin 3) → S × ℝ
  /-- The discs of the polygons on the sphere of a 3-cell, in the order in which its flattening
  puts them in. -/
  boundaryDisc : ∀ c, Fin (boundary c).polygons.reverse.length → ℂ → EuclideanSpace ℝ (Fin 3)
  /-- Every interior 2-cell has a side. -/
  innerSides_ne_nil : ∀ f, innerSides f ≠ []
  /-- The interior edges are continuous. -/
  continuousOn_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  /-- An interior edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (edge e) (Ioo 0 1)
  /-- The ends of the interior edges are vertices. -/
  edge_ends : ∀ e, ∀ u ∈ ({0, 1} : Set ℝ), edge e u ∈
    range vertex ∪ range (fun v => (Δ.vertex v, (0 : ℝ))) ∪ range fun v => (Δ'.vertex v, (1 : ℝ))
  /-- The interior 2-cells are continuous on the closed disc. -/
  continuousOn_face : ∀ f, ContinuousOn (face f) (closedBall 0 1)
  /-- They are injective on the open disc. -/
  face_injOn : ∀ f, InjOn (face f) (ball 0 1)
  /-- On the boundary they run along their sides. -/
  face_side : ∀ f (i : Fin (innerSides f).length), ∀ u ∈ Icc (0 : ℝ) 1,
    face f (polygonSidePoint (innerSides f).length i u) =
      Sum.elim (Sum.elim edge fun e t => (Δ.edge e t, (0 : ℝ))) (fun e t => (Δ'.edge e t, (1 : ℝ)))
        (innerSides f)[i].1 (cond (innerSides f)[i].2 u (1 - u))
  /-- The 3-cells are continuous on the closed ball. -/
  continuousOn_cell : ∀ c, ContinuousOn (cell c) (closedBall 0 1)
  /-- They are injective on the open ball. -/
  cell_injOn : ∀ c, InjOn (cell c) (ball 0 1)
  /-- The open cells are disjoint. -/
  cells_disjoint : Pairwise (Function.onFun Disjoint
    (Sum.elim (Sum.elim (fun v => {vertex v}) (fun e => edge e '' Ioo 0 1))
      (Sum.elim (fun f => face f '' ball 0 1) (fun c => cell c '' ball 0 1))))
  /-- The interior cells and the two ends fill the product. -/
  cells_cover : range vertex ∪ (⋃ e, edge e '' Ioo 0 1) ∪ (⋃ f, face f '' ball 0 1) ∪
    (⋃ c, cell c '' ball 0 1) = (univ : Set S) ×ˢ Ioo (0 : ℝ) 1
  /-- The discs of a sphere are continuous. -/
  continuousOn_boundaryDisc : ∀ c i, ContinuousOn (boundaryDisc c i) (closedBall 0 1)
  /-- They are injective on the open disc. -/
  boundaryDisc_injOn : ∀ c i, InjOn (boundaryDisc c i) (ball 0 1)
  /-- They cover the sphere. -/
  boundaryDisc_cover : ∀ c, (⋃ i, boundaryDisc c i '' closedBall 0 1) = sphere 0 1
  /-- The open discs on one sphere are disjoint. -/
  boundaryDisc_disjoint : ∀ c i j, i ≠ j →
    Disjoint (boundaryDisc c i '' ball 0 1) (boundaryDisc c j '' ball 0 1)
  /-- The map of the 3-cell is on each disc the map of its 2-cell, mirrored for a reversed one. -/
  cell_boundaryDisc : ∀ c i, ∀ z ∈ closedBall (0 : ℂ) 1, cell c (boundaryDisc c i z) =
    Sum.elim
      (Sum.elim (fun p w => (Δ.face p w, (0 : ℝ))) face)
      (Sum.elim (fun f w => face f ((starRingEnd ℂ) w))
        fun p w => (Δ'.face p ((starRingEnd ℂ) w), (1 : ℝ)))
      (boundary c).polygons.reverse[i] z
  /-- Glued sides coincide on the sphere, in opposite directions. -/
  boundaryDisc_glued : ∀ c i j (a b : ℕ),
    ((i.1, a), (j.1, b)) ∈ (boundary c).gluedSides → ∀ u ∈ Icc (0 : ℝ) 1,
      boundaryDisc c i (polygonSidePoint
          (boundaryWord _ _ innerSides (boundary c).polygons.reverse[i]).length a u) =
        boundaryDisc c j (polygonSidePoint
          (boundaryWord _ _ innerSides (boundary c).polygons.reverse[j]).length b (1 - u))
  /-- Two open sides on a sphere meet only if they are glued to one another. -/
  boundaryDisc_side_meet : ∀ c i j (a b : ℕ),
    a < (boundaryWord _ _ innerSides (boundary c).polygons.reverse[i]).length →
    b < (boundaryWord _ _ innerSides (boundary c).polygons.reverse[j]).length →
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1,
      boundaryDisc c i (polygonSidePoint
          (boundaryWord _ _ innerSides (boundary c).polygons.reverse[i]).length a u) =
        boundaryDisc c j (polygonSidePoint
          (boundaryWord _ _ innerSides (boundary c).polygons.reverse[j]).length b u') →
      (i = j ∧ a = b) ∨ ((i.1, a), (j.1, b)) ∈ (boundary c).gluedSides ∨
        ((j.1, b), (i.1, a)) ∈ (boundary c).gluedSides

namespace CylinderDecomposition

variable {Δ Δ' : CellDecomposition o} (W : CylinderDecomposition Δ Δ')

instance : Fintype W.InnerFace := W.fintypeFace

instance : Fintype W.InnerEdge := W.fintypeEdge

instance : Fintype W.InnerVertex := W.fintypeVertex

instance : Fintype W.Cell := W.fintypeCell

instance : DecidableEq W.InnerEdge := W.decEqEdge

end CylinderDecomposition

end Canon.TuraevViro
