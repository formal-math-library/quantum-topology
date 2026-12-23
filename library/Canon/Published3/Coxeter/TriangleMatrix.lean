/-
Coxeter matrices of rank three.
-/
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# The Coxeter matrix of a triangle group

The reflections in the sides of a triangle with the angles `π / n`, `π / p` and `π / q` are the
simple reflections of a Coxeter system of rank three.  The triangle lies in the sphere, in the
Euclidean or in the hyperbolic plane, according to the sum of its angles.

## Main definition

* `Published3.triangleCoxeterMatrix n p q`: the Coxeter matrix.
-/

namespace Published3

/-- The Coxeter matrix of the Coxeter system `[n, p, q]` with three simple reflections `s`, `r` and
`t`: it has the entries `m_sr = n`, `m_st = p` and `m_rt = q`.  The reflections `s`, `r`, `t` are
numbered `0`, `1`, `2`.

See more: libedinsky-gentle-intro-soergel p.7
Convention: as in Mathlib, the entry `0` stands for `∞`. -/
def triangleCoxeterMatrix (n p q : ℕ) (hn : n ≠ 1) (hp : p ≠ 1) (hq : q ≠ 1) :
    CoxeterMatrix (Fin 3) where
  M := !![1, n, p; n, 1, q; p, q, 1]
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

end Published3
