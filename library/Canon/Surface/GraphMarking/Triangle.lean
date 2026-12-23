/-
Triangles of arcs in the standard pair of pants.
-/
import Canon.Surface.PlanarModel

/-!
# Triangles in a pair of pants

The standard pair of pants is the disc of radius `2` with holes of radius `1/2` about `-1` and `1`.
A triangle joins the lowest points of its three boundary circles pairwise by arcs.  They cut the
open pair of pants into two open discs.  A surface with a triangle in each of its pairs of pants is
a pants decomposition with seams.

## Main definitions

* `FurtherTheory.IsPantsTriangle`: three arcs which meet only at their ends.
* `FurtherTheory.IsStraightTriangle`: triangles whose edges are segments.
-/

open Surface.Planar

namespace FurtherTheory

/-- A *triangle* in the standard pair of pants, the disc of radius `R = 2` with holes about the
points `-1` and `1` of `a`: the set `G` of its edges consists of three arcs which join the lowest
points of the boundary circles pairwise and meet only at their ends.  The set `D` of distinguished
edges is empty.

The edges cut the open pair of pants into two open discs, and each edge lies on the frontier of
both.  This is so for all isotopy classes of the arcs: a hole inside the triangle touches it in a
marked point.

Triangles are a family of graphs on discs with holes, a parameter of `FurtherTheory.Marking`.  The
radius `R` and the holes `a` are arguments for this reason; only the pair of pants has triangles.

See more: standard textbooks
Convention: the seam graphs of the completeness theorem, which asks for no disc: the isotopy classes of the arcs are free, so a hole may lie inside the triangle. One marked point on each boundary circle, where the two arcs that reach it end. -/
def IsPantsTriangle (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) : Prop :=
  R = 2 ∧ a = pantsHoles ∧ D = ∅ ∧ ∃ A B C : Set ℂ,
    IsPantsArc A leftPoint rightPoint ∧ IsPantsArc B leftPoint outerPoint ∧
      IsPantsArc C rightPoint outerPoint ∧ A ∩ B = {leftPoint} ∧ A ∩ C = {rightPoint} ∧
        B ∩ C = {outerPoint} ∧ G = {A, B, C}

/-- The *straight triangle* in the standard pair of pants: its edges are the three segments between
the lowest points of the boundary circles.  No other triangle has straight edges.  It lies below the
holes, so it bounds a disc in the pair of pants.

See more: standard textbooks
Convention: the standard seams of a pair of pants, the disc of radius 2 with holes of radius 1/2 about -1 and 1. They join the lowest points of its boundary circles, the marked points. As a family of graphs on discs with holes it has this one member, with no distinguished edge. -/
def IsStraightTriangle (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) : Prop :=
  R = 2 ∧ a = pantsHoles ∧ D = ∅ ∧ G = {segment ℝ leftPoint rightPoint,
    segment ℝ leftPoint outerPoint, segment ℝ rightPoint outerPoint}

end FurtherTheory
