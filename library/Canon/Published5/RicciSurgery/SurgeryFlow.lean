/-
Ricci flows with surgery on closed three-manifolds.
-/
import Canon.Published5.RicciSurgery.Removable
import Canon.Published5.RicciSurgery.ScalarCurvature
import Canon.Riemannian.RicciFlow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Ricci flows with surgery

A Ricci flow with surgery consists of Ricci flows on closed three-manifolds, one after the other. At
the end of each of them but the last one the manifold is cut along two-spheres; the part that is
kept, closed with balls, is the next manifold.

* `Published5.RicciSurgery.SurgeryFlow`: the Ricci flows with surgery.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

namespace Published5.RicciSurgery

/-- A Ricci flow with surgery on closed three-manifolds, with finitely many surgeries.

The manifold number `i` has a Ricci flow from the time `start i` to the time `finish i`. At the time
`finish i` it is cut along finitely many two-spheres. A part of it is kept, with its metric, and the
rest is thrown away. The next manifold, whose flow starts at the same time, is the part that was
kept, closed with balls along these spheres; the balls may have any metric.

See more: Kleiner, Lott (2008), Notes on Perelman's papers, 68
See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, evolving Riemannian manifold
Convention: a surgery is made while the metric is still smooth on the whole manifold, so each flow includes its last time; the times are those of a compact interval, so there are finitely many surgeries; where the sources only ask that successive manifolds share a compact part, here, as in all their surgeries, the rest of the next manifold consists of glued balls. -/
structure SurgeryFlow where
  /-- The number of surgeries. -/
  card : ℕ
  /-- The manifolds. -/
  carrier : Fin (card + 1) → Type u
  /-- Each of them is a topological space, … -/
  [topologicalSpace (i : Fin (card + 1)) : TopologicalSpace (carrier i)]
  /-- … Hausdorff … -/
  [t2Space (i : Fin (card + 1)) : T2Space (carrier i)]
  /-- … and compact, … -/
  [compactSpace (i : Fin (card + 1)) : CompactSpace (carrier i)]
  /-- … with charts in `ℝ³` … -/
  [chartedSpace (i : Fin (card + 1)) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (carrier i)]
  /-- … that are smooth. -/
  [isManifold (i : Fin (card + 1)) : IsManifold (𝓡 3) ∞ (carrier i)]
  /-- The time at which a manifold appears. -/
  start : Fin (card + 1) → ℝ
  /-- The time of the surgery on a manifold, or the last time of the flow. -/
  finish : Fin (card + 1) → ℝ
  /-- The surgery takes no time. -/
  start_succ (i : Fin card) : start i.succ = finish i.castSucc
  /-- The metrics of the manifolds. -/
  metric (i : Fin (card + 1)) : ℝ → RiemannianMetric 3 (carrier i)
  /-- They are Ricci flows. -/
  isRicciFlowOn (i : Fin (card + 1)) :
    Riemannian.IsRicciFlowOn (metric i) (Icc (start i) (finish i))
  /-- The part of a manifold that is kept in the surgery. -/
  kept (i : Fin card) : Opens (carrier i.castSucc)
  /-- The map from this part to the next manifold. -/
  next (i : Fin card) : kept i → carrier i.succ
  /-- The next manifold is this part, closed with balls along two-spheres. -/
  isClosing_next (i : Fin card) : IsClosing (next i)
  /-- The part that is kept keeps its metric. -/
  inner_next (i : Fin card) (p : kept i) (v w : TangentSpace (𝓡 3) p) :
    (metric i.succ (start i.succ)).inner (next i p) (mfderiv (𝓡 3) (𝓡 3) (next i) p v)
        (mfderiv (𝓡 3) (𝓡 3) (next i) p w) =
      (metric i.castSucc (finish i.castSucc)).inner p (mfderiv (𝓡 3) (𝓡 3) Subtype.val p v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val p w)

namespace SurgeryFlow

variable (F : SurgeryFlow.{u}) (i : Fin (F.card + 1))

instance : TopologicalSpace (F.carrier i) := F.topologicalSpace i

instance : T2Space (F.carrier i) := F.t2Space i

instance : CompactSpace (F.carrier i) := F.compactSpace i

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (F.carrier i) := F.chartedSpace i

instance : IsManifold (𝓡 3) ∞ (F.carrier i) := F.isManifold i

instance : MeasurableSpace (F.carrier i) := borel _

instance : BorelSpace (F.carrier i) := ⟨rfl⟩

end SurgeryFlow

end Published5.RicciSurgery
