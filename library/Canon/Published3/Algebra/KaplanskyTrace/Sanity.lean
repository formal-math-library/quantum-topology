/-
Tests for the Kaplansky trace.
-/
import Canon.Published3.Algebra.KaplanskyTrace
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for `Published3.kaplanskyTrace`

* It is linear, has the value `n` at the identity matrix of size `n`, and the value `0` at a group
  element other than the neutral one, unlike the sum of the coefficients.  Entries off the diagonal
  do not count.
* It is a trace: `A B` and `B A` have the same value, also for matrices that are not square.
* For a finite group the left multiplication by `a` on `k[G]` has the trace `|G|` times the value at
  `a`; so the value at an idempotent is the dimension of its image divided by `|G|`.
-/

namespace Published3.KaplanskyTraceTest

open MonoidAlgebra (single)

variable {m n k G : Type*} [Fintype m] [Fintype n] [Group G]

/-- The value at a sum. -/
theorem map_add [Semiring k] (A B : Matrix n n (MonoidAlgebra k G)) :
    kaplanskyTrace (A + B) = kaplanskyTrace A + kaplanskyTrace B := by
  simp [kaplanskyTrace]

/-- The value at the identity matrix is its size. -/
theorem one [Semiring k] [DecidableEq n] :
    kaplanskyTrace (1 : Matrix n n (MonoidAlgebra k G)) = Fintype.card n := by
  simp [kaplanskyTrace, Matrix.trace]

/-- The value at a group element, as a matrix of size one. -/
theorem groupElement [Semiring k] [DecidableEq G] (g : G) :
    kaplanskyTrace (Matrix.of fun _ _ : Unit => single g (1 : k)) = if g = 1 then 1 else 0 := by
  simp [kaplanskyTrace, Matrix.trace, Finsupp.single_apply]

/-- The generator `-1` of a group with two elements has the value `0`. -/
theorem generator :
    kaplanskyTrace (Matrix.of fun _ _ : Unit => single (-1 : ℤˣ) (1 : ℤ)) = 0 :=
  (groupElement (-1 : ℤˣ)).trans (if_neg (by decide))

/-- The entries off the diagonal do not count. -/
theorem off_diagonal :
    kaplanskyTrace (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℤ ℤˣ)) = 0 := by
  simp [kaplanskyTrace, Matrix.trace]

/-- The coefficient of the neutral element is a trace on the group ring. -/
theorem coeff_one_mul_comm [CommSemiring k] (x y : MonoidAlgebra k G) :
    (x * y).coeff 1 = (y * x).coeff 1 := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [add_mul, mul_add, ha, hb]
    | single h s =>
      have e : g * h = 1 ↔ h * g = 1 := mul_eq_one_comm
      simp [MonoidAlgebra.single_mul_single, Finsupp.single_apply, e, _root_.mul_comm r s]

/-- The Kaplansky trace is a trace. -/
theorem mul_comm [CommSemiring k] (A : Matrix m n (MonoidAlgebra k G))
    (B : Matrix n m (MonoidAlgebra k G)) : kaplanskyTrace (A * B) = kaplanskyTrace (B * A) := by
  simp only [kaplanskyTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp only [coeff_one_mul_comm]

/-- For a finite group, `|G|` times the value at `a` is the trace of the left multiplication by
`a`. -/
theorem card_mul [Field k] [Fintype G] (a : MonoidAlgebra k G) :
    Fintype.card G * kaplanskyTrace (Matrix.of fun _ _ : Unit => a) =
      LinearMap.trace k (MonoidAlgebra k G) (LinearMap.mulLeft k a) := by
  classical
  have h (x : G) : (a * single x 1).coeff x = a.coeff 1 := by
    simp
  have e (x : G) : LinearMap.toMatrix (.ofRepr (MonoidAlgebra.coeffLinearEquiv k))
      (.ofRepr (MonoidAlgebra.coeffLinearEquiv k)) (LinearMap.mulLeft k a) x x = a.coeff 1 := by
    rw [LinearMap.toMatrix_apply, ← h x]
    rfl
  rw [LinearMap.trace_eq_matrix_trace k (.ofRepr (MonoidAlgebra.coeffLinearEquiv k)), Matrix.trace]
  simp only [Matrix.diag_apply, e]
  simp [kaplanskyTrace, Matrix.trace]

end Published3.KaplanskyTraceTest
