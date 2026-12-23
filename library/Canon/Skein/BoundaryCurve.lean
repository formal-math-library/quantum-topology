/-
Boundary curves and boundary arcs in a surface with marked points, after Muller.
-/
import Canon.Skein.SimpleMulticurveClass

/-!
# Boundary curves and boundary arcs

Let `S` be a smooth surface with boundary and `M` a set of points of `S`, the marked points. A
curve in `(S, M)` is an immersed arc between marked points or an immersed loop, and curves are
deformed through curves only. A boundary curve is a simple curve which can be deformed onto a
part of the boundary of `S`, and a boundary arc is a boundary curve which is an arc. Muller
inverts the boundary curves in the skein algebra of the marked surface.

Curves are the parametrised curves `Skein.HomotopicMulticurves.MarkedCurve`, with their
homotopies `MarkedCurve.Homotopic`, and a curve is simple when it forms a simple multicurve
by itself (`Skein.IsSimpleMulticurve`).

## Main definitions

* `Skein.HomotopicMulticurves.MarkedCurve.IsBoundaryParallel c`: the curve `c` is a boundary
  curve.
* `Skein.HomotopicMulticurves.MarkedCurve.IsBoundaryParallelArc c`: the curve `c` is a boundary
  arc.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.HomotopicMulticurves.MarkedCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- A **boundary curve** in the surface `S` with the set `M` of marked points: a simple curve
which is homotopic to a curve lying in the boundary of `S`.

The curve `c` is an arc between marked points or a loop. It is a boundary curve when it is
simple, that is, when the multicurve with the one member `c` is simple
(`Skein.IsSimpleMulticurve`: the curve is transverse, has no crossing, and is neither an unknot
nor a contractible arc), and when `c` is homotopic to some curve `d` all of whose points lie
in the boundary of `S`. Homotopic is meant for curves (`MarkedCurve.Homotopic`): during the
deformation the curve stays immersed, the end points of an arc stay fixed and no other point
meets a marked point, and at the end the curve may be run backwards.

A boundary curve need not lie in the boundary itself. One which is an arc ends at marked points
on the boundary; one which is a loop is homotopic to a loop in the boundary, which meets no
marked point. A surface without boundary has no boundary curve.

See more: muller-skein-cluster-marked-surfaces p.19
Convention: curves are the parametrised curves of `Skein.HomotopicMulticurves.MarkedCurve`, on any smooth surface with corners and any set `M` of marked points; the source asks for a compact oriented surface with finitely many marked points on its boundary. -/
def IsBoundaryParallel (c : MarkedCurve I S M) : Prop :=
  IsSimpleMulticurve ({c} : Multiset (MarkedCurve I S M)) ∧
    ∃ d : MarkedCurve I S M, range d.toFun ⊆ I.boundary S ∧ c.Homotopic d

/-- A **boundary arc** in the surface `S` with the set `M` of marked points: a simple arc which
is homotopic to an arc lying in the boundary of `S`.

The curve `c` is a boundary arc when it is an arc, so that its two ends are marked points,
when it is simple, that is, when the multicurve with the one member `c` is simple
(`Skein.IsSimpleMulticurve`: the arc is transverse, has no crossing and is not a contractible
arc), and when `c` is homotopic to some arc `d` all of whose points lie in the boundary of
`S`. Homotopic is meant for curves (`MarkedCurve.Homotopic`): during the deformation the arc
stays immersed, its end points stay fixed and its other points stay off the marked points, and
at the end the arc may be run backwards.

A boundary arc is the same as a boundary curve (`MarkedCurve.IsBoundaryParallel`) which is an
arc, since a curve homotopic to an arc is an arc. Its two ends are marked points on the
boundary of `S`.

See more: muller-skein-cluster-marked-surfaces p.30
See more: muller-skein-cluster-marked-surfaces p.19
Convention: curves are the parametrised curves of `Skein.HomotopicMulticurves.MarkedCurve`, an arc being a map of `[0, 1]`, on any smooth surface with corners and any set `M` of marked points; the source asks for a compact oriented surface with finitely many marked points on its boundary. -/
def IsBoundaryParallelArc (c : MarkedCurve I S M) : Prop :=
  c.loop = false ∧ IsSimpleMulticurve ({c} : Multiset (MarkedCurve I S M)) ∧
    ∃ d : MarkedCurve I S M, d.loop = false ∧ range d.toFun ⊆ I.boundary S ∧ c.Homotopic d

end Skein.HomotopicMulticurves.MarkedCurve
