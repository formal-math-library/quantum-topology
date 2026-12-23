/-
Simple closed curves, simple arcs and crosscuts in `ℂ`.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Segment
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.UnitInterval

/-!
# Plane Jordan curves: basic notions

This file fixes the terms in which the Jordan–Schoenflies theorem is proved. It contains
definitions only: Jordan curves and arcs as subsets of `ℂ`, the inside of a set, and the ways in
which arcs and segments may meet a curve.

## Main definitions

* `Schoenflies.IsJordan`: being a simple closed curve in the plane.
* `Schoenflies.IsArc`: being a simple arc with two prescribed endpoints.
* `Schoenflies.ins`: the union of the bounded components of the complement of a set.
* `Schoenflies.IsCrosscut`: being an arc that runs through the inside and ends on the set.
* `Schoenflies.IsSplit`: a decomposition of a set into two arcs sharing just their endpoints.
* `Schoenflies.Accessible`: being reachable from the inside along a straight segment.
-/
noncomputable section
open Set Topology Metric

namespace Schoenflies

/-- `IsJordan J` says that `J` is a Jordan curve: some continuous injection of the circle into the
plane has range `J`. -/
def IsJordan (J : Set ℂ) : Prop :=
  ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = J

/-- `IsArc E u v` says that `E` is a simple arc starting at `u` and ending at `v`: some continuous
injection of the unit interval into the plane has range `E`, with value `u` at `0` and value `v`
at `1`. -/
def IsArc (E : Set ℂ) (u v : ℂ) : Prop :=
  ∃ g : unitInterval → ℂ,
    Continuous g ∧ Function.Injective g ∧ range g = E ∧ g 0 = u ∧ g 1 = v

/-- `ins J` is the inside of `J`. A point belongs to it when it avoids `J` and the component of
`Jᶜ` containing it is bounded. -/
def ins (J : Set ℂ) : Set ℂ :=
  {p | p ∉ J ∧ Bornology.IsBounded (connectedComponentIn Jᶜ p)}

/-- `IsCrosscut K E u v` says that the arc `E` joins two points `u` and `v` of `K` and, apart from
these endpoints, stays in the inside of `K`. -/
def IsCrosscut (K E : Set ℂ) (u v : ℂ) : Prop :=
  IsArc E u v ∧
    u ∈ K ∧ v ∈ K ∧
    E \ {u, v} ⊆ ins K

/-- `IsSplit K E F u v` says that `K` is the union of two arcs `E` and `F`, each going from `u` to
`v`, whose only common points are `u` and `v`. -/
def IsSplit (K E F : Set ℂ) (u v : ℂ) : Prop :=
  IsArc E u v ∧ IsArc F u v ∧
    E ∪ F = K ∧ E ∩ F = {u, v}

/-- `Accessible J z` says that `z` can be reached in a straight line from the inside of `J`: there
is a nondegenerate segment ending at `z` which, once `z` is removed, is contained in `ins J`. -/
def Accessible (J : Set ℂ) (z : ℂ) : Prop :=
  ∃ p, p ≠ z ∧ segment ℝ p z \ {z} ⊆ ins J

end Schoenflies
