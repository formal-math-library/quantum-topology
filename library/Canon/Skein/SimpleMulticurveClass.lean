import Canon.Skein.HomotopicMulticurves
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Ray
import Mathlib.Topology.Maps.Basic

/-!
# Simple multicurves and their homotopy classes

A multicurve in a surface with marked points is simple when it is transverse, has no crossings,
and none of its curves is an unknot or a contractible arc. The set `SMulti` of Muller is the set
of homotopy classes of simple multicurves.

Curves are the parametrised curves `Skein.HomotopicMulticurves.MarkedCurve`: arcs are maps of
`[0, 1]` with their two ends at marked points, loops are maps of the line of period one, and a
multicurve is a finite collection of curves in which a curve may be repeated.

## Main definitions

* `Skein.IsSimpleMulticurve X`: the multicurve `X` is simple.
* `Skein.SimpleMulticurveClass I M`: the set of homotopy classes of simple multicurves in the
  surface with the set `M` of marked points.
* `Skein.SimpleMulticurveClass.mk X hX`: the class of the simple multicurve `X`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

open HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

namespace HomotopicMulticurves.MarkedCurve

/-- The parameters of a curve, one for each point of its source: the interval `[0, 1]` for an
arc, and one period `[0, 1)` for a loop. -/
def params (loop : Bool) : Set ℝ := if loop then Ico 0 1 else Icc 0 1

/-- The vector along which the curve `c` leaves its point of parameter `t`: the velocity of `c`
at `t`, except at the parameter `1`, the final end of an arc, where it is the opposite of the
velocity. At an end of an arc this vector points from the marked point into the arc. -/
noncomputable def outward (c : MarkedCurve I S M) (t : ℝ) : E :=
  if t = 1 then -mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ)
  else mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ)

/-- The curve `c` is an **unknot**: a loop which does not cross itself and is the boundary
circle of a disc embedded in the surface which contains no marked point. The disc is the image
of a topological embedding of the closed unit disc of the complex plane. -/
def IsUnknot (c : MarkedCurve I S M) : Prop :=
  c.loop = true ∧ InjOn c.toFun (Ico 0 1) ∧
    ∃ e : Metric.closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding e ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = range c.toFun ∧ ∀ z, e z ∉ M

/-- The curve `c` is a **contractible arc**: an arc which cuts out a disc. It does not cross
itself, its two ends are at one marked point, and it is the boundary circle of a disc embedded
in the surface which contains no other marked point. -/
def IsContractibleArc (c : MarkedCurve I S M) : Prop :=
  c.loop = false ∧ InjOn c.toFun (Ioo 0 1) ∧ c.toFun 0 = c.toFun 1 ∧
    ∃ e : Metric.closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding e ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = range c.toFun ∧ ∀ z, e z ∈ M → e z = c.toFun 0

end HomotopicMulticurves.MarkedCurve

open Classical in
/-- The strands of the multicurve `X` at the point `p`: the pairs of a member of `X` and a
parameter at which this member passes through `p`. A curve which occurs several times in `X`
gives separate strands for each of its copies. -/
def multicurveStrands (X : Multiset (MarkedCurve I S M)) (p : S) : Set (X × ℝ) :=
  {s | s.2 ∈ MarkedCurve.params s.1.1.loop ∧ s.1.1.toFun s.2 = p}

/-- The multicurve `X` is **transverse**: at every point any two different strands have
different tangent directions, and a point which is not marked lies on at most two strands.
Two strands at a marked point have different tangent directions when they leave the point
along different rays; two strands at another point have different tangent directions when
their tangent lines are different. -/
def IsTransverseMulticurve (X : Multiset (MarkedCurve I S M)) : Prop :=
  ∀ p : S,
    (∀ s ∈ multicurveStrands X p, ∀ s' ∈ multicurveStrands X p, s ≠ s' →
      (p ∈ M → ¬SameRay ℝ (s.1.1.outward s.2) (s'.1.1.outward s'.2)) ∧
      (p ∉ M → Submodule.span ℝ {s.1.1.outward s.2} ≠ Submodule.span ℝ {s'.1.1.outward s'.2})) ∧
    (p ∉ M → (multicurveStrands X p).encard ≤ 2)

/-- The multicurve `X` is **simple**: it is transverse, it has no crossing, and none of its
curves is an unknot or a contractible arc. A crossing is a point which is not marked and lies
on two different strands of `X`.

See more: muller-skein-cluster-marked-surfaces p.8
Convention: curves are the parametrised curves of `Skein.HomotopicMulticurves.MarkedCurve`, on any smooth surface with corners and any set of marked points; the source asks for a compact oriented surface with finitely many marked points on its boundary. -/
def IsSimpleMulticurve (X : Multiset (MarkedCurve I S M)) : Prop :=
  IsTransverseMulticurve X ∧ (∀ p ∉ M, (multicurveStrands X p).Subsingleton) ∧
    ∀ c ∈ X, ¬c.IsUnknot ∧ ¬c.IsContractibleArc

variable (I M) in
/-- The set **`SMulti`** of homotopy classes of simple multicurves in the surface `S` with the
set `M` of marked points: the simple multicurves, two of them being identified when they are
homotopic multicurves, that is, when a bijection between their curves sends each curve to a
curve homotopic to it.

See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.14
Convention: curves are the parametrised curves of `Skein.HomotopicMulticurves.MarkedCurve`, on any smooth surface with corners and any set of marked points; the source asks for a compact oriented surface with finitely many marked points on its boundary. -/
def SimpleMulticurveClass : Type _ :=
  Quot fun X Y : {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X} =>
    HomotopicMulticurves X.1 Y.1

/-- The homotopy class of a simple multicurve. -/
def SimpleMulticurveClass.mk (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X) :
    SimpleMulticurveClass I M :=
  Quot.mk _ ⟨X, hX⟩

end Skein
