/-
The meet of two elements of a Coxeter group in the weak order.
-/
import Canon.Lemmas.Links3.Coxeter.WeakMeet

/-!
# Meets in the weak order

Two elements of a Coxeter group, finite or not, have a greatest lower bound in the weak order: a
greatest common prefix.

## Main definitions

* `Published3.Coxeter.weakMeet cs v w`: the meet of `v` and `w`.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **meet** `v ∧ w` of two elements of a Coxeter group: their greatest lower bound in the weak
order, for which `v ≤ w` means that `w = v u` with `ℓ(w) = ℓ(v) + ℓ(u)`.

See more: paris-braid-groups-artin p.17 -/
noncomputable def weakMeet (v w : W) : W :=
  (exists_meet cs v w).choose

end Published3.Coxeter
