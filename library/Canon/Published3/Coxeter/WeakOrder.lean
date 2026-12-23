/-
The weak order of a Coxeter group.
-/
import Mathlib.GroupTheory.Coxeter.Length

/-!
# The weak order of a Coxeter group

An element `v` of a Coxeter group is a prefix of `w` when a reduced word of `w` begins with a
reduced word of `v`, that is when the lengths of `v` and of `v⁻¹ w` add up to the length of `w`.
This is a partial order on the group, the weak order.

## Main definitions

* `Published3.Coxeter.weakOrder cs`: the weak order on the group of the Coxeter system `cs`.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **weak order** of a Coxeter group: `v ≤ w` when `ℓ(v) + ℓ(v⁻¹ w) = ℓ(w)`, so that `v` is
a prefix of `w`.

See more: standard textbooks
Convention: the right weak order; the cofactor `v⁻¹ w` stands on the right of `v`. -/
abbrev weakOrder : PartialOrder W where
  le v w := cs.length v + cs.length (v⁻¹ * w) = cs.length w
  le_refl w := by simp
  le_trans u v w huv hvw := by
    refine le_antisymm ?_ (by simpa using cs.length_mul_le u (u⁻¹ * w))
    have h := cs.length_mul_le (u⁻¹ * v) (v⁻¹ * w)
    rw [mul_assoc, mul_inv_cancel_left] at h
    lia
  le_antisymm v w hvw hwv := by
    have h : cs.length (v⁻¹ * w) = 0 := by lia
    rwa [cs.length_eq_zero_iff, inv_mul_eq_one] at h

end Published3.Coxeter
