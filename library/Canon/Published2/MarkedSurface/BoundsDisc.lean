import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# Curves which bound a disc with a given number of marked points

A simple closed curve in a surface with marked points may cut off a disc.  What the curve is worth
in a skein algebra depends on the number of marked points in this disc: a loop around a disc
without marked points is trivial, and a loop around a disc with one marked point is a puncture
loop, also called peripheral.

## Main definitions

* `Published2.MarkedSurface.BoundsDisc M k C`: the curve `C` bounds a disc with `k` marked points
  inside.
* `Published2.MarkedSurface.IsTrivialOrPunctureLoop M C`: the curve `C` is a trivial loop or a
  puncture loop.
-/

open Topology

namespace Published2.MarkedSurface

variable {X : Type*} [TopologicalSpace X]

/-- The curve `C` in the surface `X` with the set `M` of marked points **bounds a disc with `k`
marked points**: there is an embedded closed disc in `X` whose boundary circle is `C` and whose
interior contains exactly `k` points of `M`.

On a sphere a curve bounds two discs, and the two numbers of marked points may differ.

See more: moon-wong-roger-yang-skein p.8
See more: fkl-dimension-trace p.6
Convention: stated for a subset of any topological space, with a topologically embedded disc and any number `k`; the sources need `k = 0` and `k = 1`.  A marked point on `C` itself, such as the end of an arc from a marked point to itself, is not counted. -/
def BoundsDisc (M : Set X) (k : ℕ) (C : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = C ∧
    (M ∩ f '' {z | ‖(z : ℂ)‖ < 1}).encard = k

/-- The curve `C` in the surface `X` with the set `M` of marked points is a **trivial loop or a
puncture loop**: it contains no marked point, and it bounds a disc with no marked point (a trivial
loop) or with exactly one marked point (a puncture loop).

See more: moon-wong-roger-yang-skein p.8
See more: fkl-dimension-trace p.6
Convention: the loop is a subset of `X`, without parametrisation or orientation. -/
def IsTrivialOrPunctureLoop (M : Set X) (C : Set X) : Prop :=
  Disjoint C M ∧ (BoundsDisc M 0 C ∨ BoundsDisc M 1 C)

end Published2.MarkedSurface
