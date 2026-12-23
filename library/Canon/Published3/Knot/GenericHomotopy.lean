/-
The events of a generic one-parameter family of closed plane curves, and general position.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Reidemeister.GenericOpen

/-!
# Cusps, tangencies and triple points in a moving family of curves

When a link moves in space, its vertical projection is a family of closed plane curves that depends
on the time.  At most times these curves are in general position, so that they are the curves of a
link diagram.  In a generic motion this fails at isolated times only, and then in one of three
ways, which are the events behind the three Reidemeister moves: a cusp, a tangency, a triple
point.

A family of `n` closed plane curves is a map `c`: at the time `u` the `i`-th curve is `c u i`, a
curve of period `2π`.  For a family `F` of links in space it is
`fun u i t => Diagram.vertProj (F u i t)`.

## Main definitions

* `Published3.PlaneHomotopy.IsSmoothOn c U`: during the times of `U` the family `c` is a smooth
  family of closed curves.
* `Published3.PlaneHomotopy.IsCuspAt c e`, `IsTangencyAt c e`, `IsTripleAt c e`: the three events,
  at the time `e`.
* `Published3.PlaneHomotopy.IsInGeneralPosition c`: the family is in general position between the
  times `0` and `1`.
-/

open scoped ContDiff Topology

namespace Published3.PlaneHomotopy

variable {n : ℕ}

/-- During the times of the set `U` the family `c` is a smooth family of `n` closed plane curves:
the position `c u i t` is a smooth function of the time `u` in `U` and the parameter `t` together,
and each curve has period `2π`. -/
def IsSmoothOn (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (U : Set ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c p.1 i p.2) (U ×ˢ Set.univ) ∧
    ∀ u ∈ U, Function.Periodic (c u i) (2 * Real.pi)

/-- At the time `e` the moving family `c` of closed plane curves passes through a **cusp**, the
event behind the first Reidemeister move.  The family is smooth near this time.  At the time `e`
one curve has an ordinary cusp, a point where its velocity vanishes while its second and third
derivatives are linearly independent, and the family crosses this situation transversally: the
rate at which the velocity changes with the time is not a multiple of the acceleration, so that a
small loop is born or dies.  This is the only singularity at the time `e`: the velocities vanish
nowhere else, all double points are transversal, and there is no triple point.

See more: standard textbooks -/
def IsCuspAt (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  (∃ U ∈ 𝓝 e, IsSmoothOn c U) ∧ ∃ i t, Diagram.IsCuspTime c e i t

/-- At the time `e` the moving family `c` of closed plane curves passes through a **tangency**, the
event behind the second Reidemeister move.  The family is smooth near this time.  At the time `e`
two branches touch, with contact of order exactly one, and they pass through each other with
nonzero speed, so that two crossings are born or die.  This is the only singularity at the time
`e`: the curves are immersed, all other double points are transversal, and there is no triple
point.

See more: standard textbooks -/
def IsTangencyAt (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  (∃ U ∈ 𝓝 e, IsSmoothOn c U) ∧ ∃ i j s t, Diagram.IsTangencyTime c e i j s t

/-- At the time `e` the moving family `c` of closed plane curves passes through a **triple point**,
the event behind the third Reidemeister move.  The family is smooth near this time.  At the time
`e` three branches pass through one point, any two of them transversally, and the triple point
does not persist to first order: one branch moves across the crossing of the two others with
nonzero speed.  This is the only singularity at the time `e`: the curves are immersed, all double
points are transversal, no fourth branch passes through the point, and there is no other triple
point.

See more: standard textbooks -/
def IsTripleAt (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  (∃ U ∈ 𝓝 e, IsSmoothOn c U) ∧ ∃ i j k s t r, Diagram.IsTripleTime c e i j k s t r

/-- The moving family `c` of closed plane curves is in **general position** between the times `0`
and `1`: it is a smooth family there, and at each of these times the curves are in general
position, that is immersed with transversal double points and without triple points, or else the
time lies strictly between `0` and `1` and the family passes through a single event, a cusp, a
tangency or a triple point.  A smooth family of links in space is in general position when the
family of its vertical projections is.

See more: standard textbooks -/
def IsInGeneralPosition (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsSmoothOn c (Set.Icc 0 1) ∧ ∀ e ∈ Set.Icc (0 : ℝ) 1,
    Reidemeister.IsGeneric (2 * Real.pi) (c e) ∨
      e ∈ Set.Ioo (0 : ℝ) 1 ∧ (IsCuspAt c e ∨ IsTangencyAt c e ∨ IsTripleAt c e)

end Published3.PlaneHomotopy
