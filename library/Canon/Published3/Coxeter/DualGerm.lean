import Canon.GarsideBaxter.CoxeterInterval
import Canon.Published3.Garside.BalancedInterval

/-!
# The dual germ of a Coxeter group

The reflection length of a Coxeter group is constant on conjugacy classes, so that each interval
`[1, w]` is balanced and carries a germ. If `w` is a Coxeter element of a finite Coxeter group, the
interval is the lattice of the noncrossing partitions, and the monoid of the germ is the dual braid
monoid.

## Main definitions

* `Published3.Coxeter.dualGerm cs w`: the germ of the interval `[1, w]`.
-/

namespace Published3.Coxeter

open GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- Each interval for the reflection length is balanced, since `w x⁻¹` is conjugate to `x⁻¹ w`. -/
theorem isBalancedInterval_reflectionLength : IsBalancedInterval (reflectionLength cs) w := by
  intro x
  have h := reflectionLength_conj cs x (x⁻¹ * w)
  rw [mul_inv_cancel_left] at h
  rw [PrefixLE, h, add_comm]

/-- The **dual germ** of a Coxeter group and an element `w`: the interval `[1, w]` for the
reflection length, in which the product of `u` and `v` is `u * v` if this lies in the interval and
its reflection length is the sum of those of `u` and `v`, and is not defined otherwise.

See more: standard notion (D. Bessis, The dual braid monoid)
Convention: any element `w` is allowed in place of a Coxeter element, and the Coxeter group may be infinite; then the interval need not be a lattice. -/
noncomputable def dualGerm : Germ (reflectionInterval cs w) :=
  intervalGerm (reflectionLength cs) w (reflectionLength_one cs) (reflectionLength_mul_le cs)
    (isBalancedInterval_reflectionLength cs w)

end Published3.Coxeter
