/-
The Coxeter matrix of a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# The Coxeter matrix of a Cartan datum

The Weyl group of a Cartan datum with Cartan matrix `a` is a Coxeter group on the index set: the
order `m i j` of the product of the simple reflections `s_i` and `s_j` is determined by
`a i j * a j i`.  This file records the matrix `m`, in Mathlib's convention in which the entry
`0` stands for `∞`.  Its braid group is the braid group of the Cartan datum.

## Main definitions

* `QuantumGroup.CartanDatum.coxeterMatrix C`: the Coxeter matrix of `C`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The Coxeter matrix `(m i j)` of a Cartan datum: `m i i = 1`, and for `i ≠ j` the entry
`m i j` is `2`, `3`, `4`, `6` according as `a i j * a j i` is `0`, `1`, `2`, `3`, and is infinite,
recorded by the entry `0`, when `a i j * a j i ≥ 4`.

See more: standard textbooks
See more: kamnitzer-tingley-crystal-commutor-r-matrix p.6
Convention: infinity is the entry `0`, as in Mathlib; in finite type only `2`, `3`, `4`, `6` occur off the diagonal, the case of the source. -/
def coxeterMatrix : CoxeterMatrix I where
  M := Matrix.of fun i j =>
    if i = j then 1
    else if C.cartan i j * C.cartan j i = 0 then 2
    else if C.cartan i j * C.cartan j i = 1 then 3
    else if C.cartan i j * C.cartan j i = 2 then 4
    else if C.cartan i j * C.cartan j i = 3 then 6
    else 0
  isSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply]
    rw [mul_comm (C.cartan j i) (C.cartan i j)]
    simp only [eq_comm (a := j) (b := i)]
  diagonal i := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, if_neg h]
    split_ifs <;> decide

end CartanDatum

end QuantumGroup
