import Canon.Surface.Basic
import Canon.Surface.Nonorientable
import Mathlib.Data.PNat.Defs

/-!
# The types of closed surfaces

By the classification theorem a closed connected surface is, up to homeomorphism, a sphere, a
connected sum of tori or a connected sum of projective planes.  This file gives the labels of the
classification, the surfaces that have a given label, and the Euler genus.

## Main definitions

* `Published3.ClosedSurfaceType`: the labels, `orientable g` with `g ≥ 0` and `nonorientable k`
  with `k ≥ 1`.
* `Published3.ClosedSurfaceType.IsTypeOf t S`: the space `S` is a closed surface of type `t`.
* `Published3.ClosedSurfaceType.eulerGenus`: the Euler genus.
-/

namespace Published3

/-- The **topological types of closed connected surfaces**, as labels: a surface is

* orientable of genus `g ≥ 0`, that is a sphere for `g = 0` and a connected sum of `g` tori for
  `g ≥ 1`, or
* nonorientable of genus `k ≥ 1`, that is a connected sum of `k` projective planes, a sphere with
  `k` crosscaps.

See more: clay-rolfsen-ordered-groups p.32 -/
inductive ClosedSurfaceType
  /-- The orientable surface of the given genus. -/
  | orientable (genus : ℕ)
  /-- The nonorientable surface with the given number of crosscaps. -/
  | nonorientable (crosscaps : ℕ+)
  deriving DecidableEq

namespace ClosedSurfaceType

/-- The topological space `S` is a **closed connected surface of type** `t`: it is the closed
orientable surface of genus `g` if `t = orientable g`, and the closed nonorientable surface with
`k` crosscaps if `t = nonorientable k`.

See more: clay-rolfsen-ordered-groups p.32 -/
def IsTypeOf (t : ClosedSurfaceType) (S : Type*) [TopologicalSpace S] : Prop :=
  match t with
  | orientable g => Surface.IsOfType S g 0 0
  | nonorientable k => Surface.IsNonorientableOfGenus S k

/-- The **Euler genus** of a type of closed connected surfaces: twice the genus for an orientable
surface, the number of crosscaps for a nonorientable one.  It is `2` minus the Euler
characteristic.

See more: standard textbooks -/
def eulerGenus : ClosedSurfaceType → ℕ
  | orientable g => 2 * g
  | nonorientable k => k

end ClosedSurfaceType

end Published3
