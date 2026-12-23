import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.GraphMove

/-!
# Boxes along a diagram

A box along a curve of a diagram is a graph region through which the curve runs as a monotone
graph, which meets the rest of that diagram at most at a marked vertex, and in which a second
diagram consists of graphs of sections. A system of boxes has one box at each end of an arc, these
with disjoint regions, and covers all parameters; a diagram is close to the first one when in all
boxes its points and velocities are close.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable (R : GraphRegion S)

/-- The closed region of the surface. -/
def closedCarrier : Set S.carrier :=
  R.coords.invFun '' {z | z 0 ∈ Icc R.a R.b ∧ z 1 ∈ Icc (R.lo (z 0)) (R.hi (z 0))}

/-- The vertex, when the region closes at the left end. -/
def vertex : S.carrier :=
  R.coords.invFun (planePoint R.a (R.lo R.a))

end GraphRegion

namespace CurveDiagram

variable (A B : CurveDiagram S)

/-- A region about a piece of the curve `curve` of `B`, with the strands of `A` in it. -/
structure Box where
  /-- The curve of `B`. -/
  curve : Fin B.numCurves
  /-- The first parameter. -/
  left : ℝ
  /-- The last parameter. -/
  right : ℝ
  /-- The region. -/
  region : GraphRegion S
  /-- The number of strands of `A` in the region. -/
  numGraphs : ℕ
  /-- The strands of `A` in the region as graphs. -/
  strand : Fin numGraphs → ℝ → ℝ
  left_lt_right : left < right
  right_lt : right < left + 1
  source : ∀ t ∈ Icc left right ∩ paramDomain (B.isArc curve),
    B.curve curve t ∈ region.coords.source
  monotone : ∀ t ∈ Icc left right ∩ paramDomain (B.isArc curve),
    region.coords.differential (B.curve curve t)
      (curveVelocityWithin S (B.isArc curve) (B.curve curve) t) 0 ≠ 0
  mem_band : ∀ t ∈ Icc left right ∩ paramDomain (B.isArc curve),
    region.coords (B.curve curve t) 0 ∈ Icc region.a region.b →
    (region.lo region.a = region.hi region.a → region.coords (B.curve curve t) 0 ≠ region.a) →
      region.coords (B.curve curve t) 1 ∈
        Ioo (region.lo (region.coords (B.curve curve t) 0))
          (region.hi (region.coords (B.curve curve t) 0))
  only_piece : ∀ i, ∀ t ∈ paramDomain (B.isArc i), B.curve i t ∈ region.closedCarrier →
    (i = curve ∧ ∃ k : ℤ, (B.isArc i = true → k = 0) ∧ t + k ∈ Ioo left right) ∨
      region.lo region.a = region.hi region.a ∧ B.curve i t = region.vertex
  isSection : ∀ l, region.IsSection (strand l)
  strand_mem : ∀ l, region.graph (strand l) ⊆ A.image
  exists_strand : ∀ j, ∀ s ∈ innerDomain (A.isArc j), A.curve j s ∈ region.closedCarrier →
    ∃ l, region.coords (A.curve j s) 1 = strand l (region.coords (A.curve j s) 0) ∧
      ∃ ρ : ℝ, region.coords.differential (A.curve j s)
        (curveVelocityWithin S (A.isArc j) (A.curve j) s) =
          ρ • planePoint 1 (derivWithin (strand l) (Icc region.a region.b)
            (region.coords (A.curve j s) 0))
  numGraphs_le : A.IsCrossingless → numGraphs ≤ 1

variable {A B}

/-- The parameters of a box which lie over the open interval of its region. -/
def Box.core (X : Box A B) : Set ℝ :=
  {t ∈ Ioo X.left X.right ∩ paramDomain (B.isArc X.curve) |
    X.region.coords (B.curve X.curve t) 0 ∈ Ioo X.region.a X.region.b}

/-- A box at an end of an arc: the region closes at the marked point. -/
structure Box.IsAtEnd (X : Box A B) (e : Fin B.numCurves × Bool) : Prop where
  curve_eq : X.curve = e.1
  end_mem : endParam e.2 ∈ Ioo X.left X.right
  other_end : endParam (!e.2) ∉ Icc X.left X.right
  closes : X.region.lo X.region.a = X.region.hi X.region.a
  vertex_eq : B.curve e.1 (endParam e.2) = X.region.vertex
  apply_vertex : X.region.coords X.region.vertex = planePoint X.region.a (X.region.lo X.region.a)
  increasing : 0 < X.region.coords.differential X.region.vertex
    (endVelocity S (B.curve e.1) e.2) 0
  slope_mem : (X.region.coords.differential X.region.vertex
      (endVelocity S (B.curve e.1) e.2) 1) / (X.region.coords.differential X.region.vertex
      (endVelocity S (B.curve e.1) e.2) 0) ∈ Ioo (derivWithin X.region.lo
          (Icc X.region.a X.region.b) X.region.a)
      (derivWithin X.region.hi (Icc X.region.a X.region.b) X.region.a)
  subset_core : ∀ t ∈ Icc X.left X.right ∩ innerDomain true,
    X.region.coords (B.curve e.1 t) 0 < X.region.b → t ∈ X.core

/-- A box away from the ends of the arcs. -/
def Box.IsInner (X : Box A B) : Prop :=
  X.region.lo X.region.a < X.region.hi X.region.a ∧
    Icc X.left X.right ⊆ innerDomain (B.isArc X.curve)

variable (A B) in
/-- Boxes at all ends and finitely many inner boxes, which together cover all parameters. -/
structure BoxSystem where
  /-- The box at an end of an arc. -/
  endBox : B.ends → Box A B
  /-- The number of inner boxes. -/
  numInner : ℕ
  /-- The inner boxes. -/
  innerBox : Fin numInner → Box A B
  endBox_isAtEnd : ∀ e, (endBox e).IsAtEnd e.1
  innerBox_isInner : ∀ m, (innerBox m).IsInner
  disjoint_endBox : ∀ e e', e ≠ e' →
    Disjoint (endBox e).region.carrier (endBox e').region.carrier
  cover : ∀ i, ∀ t ∈ innerDomain (B.isArc i),
    (∃ e, (endBox e).curve = i ∧ t ∈ (endBox e).core) ∨
    ∃ m, (innerBox m).curve = i ∧ ∃ k : ℤ, (B.isArc i = true → k = 0) ∧ t + k ∈ (innerBox m).core

/-- All boxes of a system. -/
def BoxSystem.box (W : BoxSystem A B) : B.ends ⊕ Fin W.numInner → Box A B :=
  Sum.elim W.endBox W.innerBox

/-- Curves whose points and velocities differ in every box by at most `η` from those of `B`. -/
def BoxSystem.IsClose (W : BoxSystem A B) (η : ℝ)
    (c : Fin B.numCurves → ℝ → S.carrier) : Prop :=
  (∀ e ∈ B.ends, c e.1 (endParam e.2) = B.curve e.1 (endParam e.2)) ∧
  ∀ x, ∀ t ∈ Icc (W.box x).left (W.box x).right ∩ paramDomain (B.isArc (W.box x).curve),
    let κ := (W.box x).region.coords
    let i := (W.box x).curve
    c i t ∈ κ.source ∧ ‖κ (c i t) - κ (B.curve i t)‖ ≤ η ∧
      ‖κ.differential (c i t) (curveVelocityWithin S (B.isArc i) (c i) t) -
        κ.differential (B.curve i t) (curveVelocityWithin S (B.isArc i) (B.curve i) t)‖ ≤ η

end CurveDiagram

end Canon.MarkedSurface

end
