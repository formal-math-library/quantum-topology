/-
Peripheral loops of punctured surfaces.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Peripheral loops

A punctured surface is a closed surface with finitely many points, the punctures, removed.  A
simple closed curve on it is peripheral when it goes once around a puncture: on one side it
cuts off a disc with one puncture.

The punctured surface is taken here as a bare topological space `X`; neither the closed surface
nor the set of punctures is part of the data.  The once-punctured disc cut off by the curve is
then a copy of the closed unit disc without its centre which is closed in `X`.

## Main definitions

* `Surface.IsPeripheralLoop C`: the subset `C` of `X` is a peripheral loop.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `C` of a topological space `X` is a *peripheral loop* if there is a closed
embedding into `X` of the closed unit disc of `ℂ` with its centre removed that maps the unit
circle onto `C`.

When `X` is a compact Hausdorff space with a finite set `V` of points removed, this says that
`C` is the boundary circle of an embedded closed disc of the compact space which contains
exactly one point of `V`, in its interior.  A compact space has no peripheral loops.

See more: fkl-unicity p.11
See more: fkl-unicity p.23
Convention: the punctured surface is a bare space, so the once-punctured disc bounded by the loop is asked to be closed in it; curves parallel to a boundary circle of a compact surface are not peripheral in this sense. -/
def IsPeripheralLoop (C : Set X) : Prop :=
  ∃ f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → X,
    IsClosedEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = C

end Surface
