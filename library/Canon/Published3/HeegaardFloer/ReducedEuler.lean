import Canon.Published3.KnotFloer.TowerMap
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Nat.Log

/-!
# The Euler characteristic of the reduced Floer homology

The Heegaard Floer homology `HF⁺` of a rational homology sphere over the field with two elements is
a module over `F₂[U]` of infinite dimension: it contains a tower, which is the image of `HF^∞` and
consists of the elements that are divisible by every power of `U`. The quotient `HF_red` by the
tower is finite, and its Euler characteristic enters the formula for Casson's invariant.

## Main definition

* `Published3.reducedEuler P d`: the Euler characteristic of the quotient of `V` by its tower.
-/

open Polynomial

namespace Published3

/-- The **Euler characteristic of the reduced Floer homology** `HF_red = HF⁺ / Im U ^ N`, `N` large.
The module `V` with the parts `P k` of degree `k` is `HF⁺` over the field with two elements, and the
sign is positive in the degrees that differ from `d` by an even number. The dimension of a finite
vector space over this field is the logarithm of its number of elements.

See more: ozsvath-szabo-absolutely-graded-floer p.8
See more: ozsvath-szabo-holomorphic-disks p.37
Convention: over the field with two elements; the grading is relative, and `d` is a degree of the tower, which counts as even. `P` is meant to grade `V`, which is not required; a degree in which the quotient is infinite counts as zero, and the sum is zero if infinitely many degrees contribute. -/
noncomputable def reducedEuler {V : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V]
    (P : ℤ → AddSubgroup V) (d : ℤ) : ℤ :=
  ∑ᶠ k : ℤ, ((k - d).negOnePow : ℤ) *
    Nat.log 2 (Nat.card ((P k).map (towerPart (ZMod 2) V).mkQ.toAddMonoidHom))

end Published3
