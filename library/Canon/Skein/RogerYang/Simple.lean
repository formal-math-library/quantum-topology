/-
Crossingless generalized framed links and the products of their generalized traces.
-/
import Canon.Skein.RogerYang.Link
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.IdealArc
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Crossingless links and generalized traces

A generalized framed link is crossingless when its bands are vertical and its cores project
injectively to the surface away from the punctures.  On the decorated Teichmüller space such a link
has a value: the product of the generalized traces of its components, lambda lengths for arcs and
twice hyperbolic cosines of half lengths for loops.

## Main definitions

* `Skein.RogerYang.Link.IsCrossingless L c a`: vertical framing, no double point in the punctured
  surface.
* `Skein.RogerYang.IsEssentialParam L c a`: a reduced multicurve, embedded in the closed surface,
  without trivial loop or puncture loop.
* `Skein.RogerYang.classicalValue x c a`: the product of the generalized traces.
-/

open scoped Manifold ContDiff
open Set Topology Teichmuller

noncomputable section

namespace Skein.RogerYang

section Crossingless

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- The maps parametrise the generalized framed link `L` as a multicurve without crossings: every
band is vertical, and no two points of the cores lie over one point of the punctured surface.  So
the projection is a family of disjoint simple loops and of simple arcs that meet only at the
punctures, and the framing is the blackboard one.  Several ends may be at one puncture, as in a
generalized multicurve: these are the links whose value under the classical limit is the product of
the generalized traces of their components.

See more: moon-wong-consequences-compatibility-skein p.8
See more: roger-yang-skein-algebra-arcs p.16
See more: moon-wong-roger-yang-skein p.8
See more: moon-wong-roger-yang-skein p.7
Convention: crossings are double points in the punctured surface: arc ends sharing a puncture, in any order of heights, are allowed, as in Moon–Wong's generalized multicurves and the curves with lambda lengths; with none shared there is no crossing in the closed surface either. -/
def Link.IsCrossingless (L : Link V) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  IsLinkParam V c a ∧ L.1 = bandSystemSet c a ∧
  (∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1) ∧
  (∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) ∧
  ∀ x ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
    ∀ y ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      x.1 = y.1 → x.1 ∉ V → x = y

/-- The maps parametrise the link `L` as a reduced multicurve: it is crossingless, no two points of
the cores lie over one point of the closed surface, and no loop is a trivial loop or a puncture
loop, that is, bounds in the closed surface a disc with at most one puncture inside.  So the loops
and arcs are simple and disjoint, an arc joins two different punctures, and at most one end is at
each puncture.

See more: roger-yang-skein-algebra-arcs p.16
See more: moon-wong-roger-yang-skein p.8
See more: roger-yang-skein-algebra-arcs p.8
Convention: read on the cores of a crossingless parametrisation. Moon–Wong's normal multicurves embed closed intervals, ends included: the ends of an arc are two different punctures and each puncture has at most one end, as ends sharing one cross there. Normal position in a triangulation is not asked. -/
def IsEssentialParam (L : Link V) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  L.IsCrossingless c a ∧
  InjOn Prod.fst ((⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ∧
  ∀ i, ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
    d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) ∧
    (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).Subsingleton

end Crossingless

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

open Classical in
/-- The generalized trace of the closed curve `k` of period one: `-2` when it bounds a disc free of
punctures, and otherwise `2 cosh (ℓ / 2)` with `ℓ` the length function of the curve, which is `2`
for a curve around one puncture.  A map that is no closed curve of the surface gets `0`. -/
def loopValue (x : DecoratedSpace ι) (k : ℝ → Sbar) : ℂ :=
  if ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι then -2
  else if h : ∃ γ : C(Circle, S), ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = k s then
    ((2 * Real.cosh (FiniteAreaSpace.lengthFunction h.choose x.forget / 2) : ℝ) : ℂ)
  else 0

open Classical in
/-- The generalized trace of the arc `k` over `[0, 1]`: its lambda length `exp (δ / 2)`, and `0`
when it is not an ideal arc, so can be shrunk into a puncture. -/
def arcValue (x : DecoratedSpace ι) (k : ℝ → Sbar) : ℂ :=
  if IsIdealArc ι (ι ⁻¹' (k '' Ioo 0 1)) then
    ((Real.exp (DecoratedSpace.signedLength x (ι ⁻¹' (k '' Ioo 0 1)) / 2) : ℝ) : ℂ)
  else 0

/-- The value of a crossingless link at a point of the decorated Teichmüller space: the product of
the generalized traces of its components.  A loop counts `-2` when it bounds a disc free of
punctures and `2 cosh (ℓ / 2)` otherwise, thus `2` around a single puncture; an arc counts its
lambda length, or `0` when it bounds a disc free of punctures with its puncture.

See more: roger-yang-skein-algebra-arcs p.16
See more: moon-wong-consequences-compatibility-skein p.8
Convention: computed on the cores of a crossingless parametrisation, where the curling number is the number of loops bounding unpunctured discs; the lambda length is `exp (δ / 2)`; arcs shrinking into a puncture count `0`; outside that domain, maps that are no curves of the surface and arcs that are not simple also count `0`. -/
def classicalValue (x : DecoratedSpace ι) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) : ℂ :=
  (∏ i, loopValue x fun s => (c i (s, 0)).1) * ∏ j, arcValue x fun t => (a j (t, 0)).1

end Skein.RogerYang
