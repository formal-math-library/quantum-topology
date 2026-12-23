/-
Dehn twists of the once-holed torus on its fundamental group, and the monodromy of the trefoil.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Dehn twists of the torus with one hole

The fundamental group of a torus with one hole is free on the classes `a` and `b` of two simple
closed curves that meet once, at the base point. The Dehn twists about the two curves act on it by
automorphisms. The complement of the trefoil fibres over the circle with this surface as fibre, and
its monodromy is the product of the two twists.

## Main definitions

* `Published3.torusTwistA`, `Published3.torusTwistB`: the twists about `a` and about `b`.
* `Published3.trefoilMonodromy`: the monodromy of the trefoil.
-/

namespace Published3

open FreeGroup

/-- **The Dehn twist of the torus with one hole about the curve `a`**, as an automorphism of the
fundamental group.  The group is free on the classes `a` and `b`, the generators `0` and `1`, of two
simple closed curves that meet once, at the base point.  The twist fixes `a`, and `b`, which crosses
the curve once, goes to `b a`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Wikipedia, Dehn twist
Convention: loops are composed from left to right, and the base point lies on the boundary of the annulus of the twist, so that the whole turn along `a` follows `b`. -/
def torusTwistA : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0, of 1 * of 0]) (lift ![of 0, of 1 * (of 0)⁻¹])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- **The Dehn twist of the torus with one hole about the curve `b`**, of the same handedness as
`Published3.torusTwistA` and with the same notation: it fixes `b`, and `a`, which crosses the curve
once in the direction opposite to that in which `b` crosses `a`, goes to `a b⁻¹`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Wikipedia, Dehn twist
Convention: as for the twist about `a`. -/
def torusTwistB : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0 * (of 1)⁻¹, of 1]) (lift ![of 0 * of 1, of 1])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- **The monodromy of the trefoil** on the fundamental group of its fibre, a torus with one hole:
the product of the Dehn twists of one handedness about two curves that meet once.

See more: ozsvath-szabo-heegaard-floer-homologies p.11
Convention: the twist about `b` comes first; the two handednesses give the two trefoils, and this one, its inverse and the product in the other order describe the same fibration up to a change of basis and of direction. -/
def trefoilMonodromy : MulAut (FreeGroup (Fin 2)) :=
  torusTwistA * torusTwistB

end Published3
