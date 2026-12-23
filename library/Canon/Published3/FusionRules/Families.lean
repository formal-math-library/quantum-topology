import Canon.CategoryTheory.Monoidal.Fusion.Examples

/-!
# The fusion rules of a group and of the integer spins of `SU(2)`

Two families of fusion rules. A family `N : L → L → L → ℕ` gives the number `N i j l` of times the
label `l` occurs in the product of the labels `i` and `j`.

* `Published3.groupFusionRule G`: the labels are the elements of the group `G`, written additively,
  and they multiply as in `G`.
* `Published3.integerSpinFusionRule m`: the labels are the integer spins `0, 1, …, m` of `SU(2)` at
  the odd level `2 m + 1`.
-/

namespace Published3

/-- The **fusion rules of a group** `G`: the labels are the elements of `G`, and the product of `a`
and `b` is the single label `a + b`. They are the structure constants of the group ring of `G` in
the basis of the group elements, and the fusion rules of the fusion categories in which every simple
object is invertible.

Convention: the group is written additively, whether or not it is commutative, so that the unit has the label `0`.

See more: egno-tensor-categories p.67 -/
def groupFusionRule (G : Type*) [AddGroup G] [DecidableEq G] (a b c : G) : ℕ :=
  if a + b = c then 1 else 0

/-- The **fusion rules of the integer spins** of `SU(2)` at the odd level `k = 2 m + 1`, known as
`(A₁, k)_{1/2}`, `PSU(2)_k` or `SO(3)_k`: the labels are the spins `0, 1, …, m`, and they multiply
by the rules of `SU(2)` at level `k`, in which the spin `i` has the label `2 i`.

See more: rowell-stong-wang-classification-mtc p.41
See more: egno-tensor-categories p.96 -/
def integerSpinFusionRule (m : ℕ) (i j l : Fin (m + 1)) : ℕ :=
  AffineSl2.fusionCoeff (2 * m + 1) (2 * i) (2 * j) (2 * l)

end Published3
