import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic

/-!
# Diagrams in general position and moves of a graph

Two diagrams are in general position when their curves together form a transverse multicurve. A
graph move changes a diagram only in a region of coordinates between the graphs of two functions,
in which it is a graph and in which a second diagram is absent or a graph too. At the left end
either nothing changes or the region closes in a wedge at a marked point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

/-- The curves of two diagrams together form a transverse multicurve. -/
def IsInGeneralPosition (A B : CurveDiagram S) : Prop :=
  IsTransverseMulticurve S (Fin.append A.isArc B.isArc) (Fin.append A.curve B.curve)

/-- The two diagrams as one. -/
def IsInGeneralPosition.union {A B : CurveDiagram S} (h : A.IsInGeneralPosition B) :
    CurveDiagram S :=
  ⟨A.numCurves + B.numCurves, Fin.append A.isArc B.isArc, Fin.append A.curve B.curve, h⟩

end CurveDiagram

/-- The open region between the graphs of two functions over an interval. -/
def bandRegion (a b : ℝ) (lo hi : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo (lo (z 0)) (hi (z 0))}

/-- In coordinates a region between two graphs over `[a, b]`, which lies in the interior away from
the marked points; at `a` it is either as at `b` or closes in a wedge at a marked point. -/
structure GraphRegion (S : MarkedSurface) where
  /-- The coordinates. -/
  coords : PlaneCoords S
  /-- The left end. -/
  a : ℝ
  /-- The right end. -/
  b : ℝ
  /-- The lower bound. -/
  lo : ℝ → ℝ
  /-- The upper bound. -/
  hi : ℝ → ℝ
  lt : a < b
  contDiffOn_lo : ContDiffOn ℝ ∞ lo (Icc a b)
  contDiffOn_hi : ContDiffOn ℝ ∞ hi (Icc a b)
  lo_lt_hi : ∀ u ∈ Ioc a b, lo u < hi u
  mem_target : ∀ u ∈ Icc a b, ∀ v ∈ Icc (lo u) (hi u), planePoint u v ∈ coords.target
  interior : ∀ u ∈ Icc a b, ∀ v ∈ Icc (lo u) (hi u), (u = a → lo a < hi a) →
    (𝓡∂ 2).IsInteriorPoint (coords.invFun (planePoint u v)) ∧
      coords.invFun (planePoint u v) ∉ S.marked
  left_end : lo a < hi a ∨ lo a = hi a ∧ coords.invFun (planePoint a (lo a)) ∈ S.marked ∧
    derivWithin lo (Icc a b) a < derivWithin hi (Icc a b) a ∧
    ((𝓡∂ 2).IsBoundaryPoint (coords.invFun (planePoint a (lo a))) →
      ∀ σ ∈ Icc (derivWithin lo (Icc a b) a) (derivWithin hi (Icc a b) a),
        ∀ w : EuclideanSpace ℝ (Fin 2),
          coords.differential (coords.invFun (planePoint a (lo a))) w = planePoint 1 σ → w 0 ≠ 0)

namespace GraphRegion

variable (R : GraphRegion S)

/-- The open region of the surface. -/
def carrier : Set S.carrier :=
  R.coords.invFun '' bandRegion R.a R.b R.lo R.hi

/-- The points of the surface over the graph of a function in the region. -/
def graph (g : ℝ → ℝ) : Set S.carrier :=
  (fun u => R.coords.invFun (planePoint u (g u))) '' Ioo R.a R.b

/-- A function whose graph runs through the region from the left end to the right one. -/
def IsSection (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g (Icc R.a R.b) ∧ (∀ u ∈ Ioc R.a R.b, g u ∈ Ioo (R.lo u) (R.hi u)) ∧
    (R.lo R.a < R.hi R.a → g R.a ∈ Ioo (R.lo R.a) (R.hi R.a)) ∧
    (R.lo R.a = R.hi R.a → g R.a = R.lo R.a ∧
      derivWithin g (Icc R.a R.b) R.a ∈
        Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a))

end GraphRegion

namespace CurveDiagram

/-- `B'` is `B` with the graph of one section changed to that of another in a graph region, in
which `A` is absent or the graph of a section. -/
def IsGraphMove (A B B' : CurveDiagram S) : Prop :=
  ∃ R : GraphRegion S, ∃ g g' : ℝ → ℝ, R.IsSection g ∧ R.IsSection g' ∧
    g =ᶠ[𝓝[Icc R.a R.b] R.b] g' ∧ (R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g') ∧
    B.image ∩ R.carrier = R.graph g ∧ B'.image ∩ R.carrier = R.graph g' ∧
    B'.image \ R.carrier = B.image \ R.carrier ∧
    (A.image ∩ R.carrier = ∅ ∨ ∃ h, R.IsSection h ∧ A.image ∩ R.carrier = R.graph h ∧
      g R.b ≠ h R.b ∧ (R.lo R.a < R.hi R.a → g R.a ≠ h R.a))

end CurveDiagram

end Canon.MarkedSurface

end
