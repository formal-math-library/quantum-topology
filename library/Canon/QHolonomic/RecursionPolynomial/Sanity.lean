/-
Tests for recursions of sequences.
-/
import Canon.QHolonomic.RecursionPolynomial
import Canon.Lemmas.QHolonomic.Action
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for recursions

* `α` is a recursion of `f` exactly when the operator `∑ α_i(Q) E ^ i` is in its recursion ideal;
* geometric and Gaussian sequences have their recursions, and others fail.
-/

noncomputable section

namespace QHolonomic.RecursionPolynomialSanity

open Polynomial QWeylAlgebra

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The operator `∑ α_i(Q) E ^ i` of the `q`-Weyl algebra in one variable. -/
def operator (q : R) (α : R[X][X]) : QWeylAlgebra R q Unit :=
  α.sum fun i c => aeval (Q q ()) c * E q () ^ i

/-- A polynomial in `Q` multiplies the value at `n` by its value at `q ^ n`. -/
lemma toEnd_aeval_Q (q : R) (c : R[X]) (f : (Unit → ℕ) → M) (n : Unit → ℕ) :
    toEnd M q (aeval (Q q ()) c) f n = c.eval (q ^ n ()) • f n := by
  induction c using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, hp, hr, eval_add,
      add_smul]
  | monomial k a =>
    rw [aeval_monomial, map_mul, Module.End.mul_apply, AlgHom.commutes, eval_monomial,
      Module.algebraMap_end_apply, Pi.smul_apply, toEnd_Q_pow_apply, smul_smul, ← pow_mul,
      mul_comm k]

/-- Being a recursion is membership in the recursion ideal. -/
theorem iff_mem_recursionIdeal (q : R) (f : ℕ → M) (α : R[X][X]) :
    IsRecursion q f α ↔ operator q α ∈ recursionIdeal q fun n : Unit → ℕ => f (n ()) := by
  rw [mem_recursionIdeal, funext_iff]
  have key : ∀ n : Unit → ℕ, toEnd M q (operator q α) (fun k => f (k ())) n =
      α.sum fun i c => c.eval (q ^ n ()) • f (n () + i) := fun n => by
    rw [operator, sum_def, map_sum, sum_def, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Module.End.mul_apply, toEnd_aeval_Q, toEnd_E_pow_apply]
    simp
  constructor
  · intro h n
    rw [key]
    exact h (n ())
  · intro h n
    exact (key fun _ => n).symm.trans (h fun _ => n)

/-- The sequence `q ^ n` is killed by `E - q`. -/
theorem geometric (q : R) : IsRecursion q (fun n => q ^ n) (X - C (C q)) := fun n => by
  rw [Polynomial.sum_over_range' _ (fun i => by simp) 2
    ((natDegree_sub_le _ _).trans_lt (by simp [natDegree_X_le])),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, coeff_X, mul_comm]

/-- The sequence `q ^ (n (n - 1) / 2)` is killed by `E - Q`, the value of `Q` being that at the
unshifted `n`. -/
theorem gaussian (q : R) : IsRecursion q (fun n => q ^ n.choose 2) (X - C X) := fun n => by
  rw [Polynomial.sum_over_range' _ (fun i => by simp) 2
    ((natDegree_sub_le _ _).trans_lt (by simp [natDegree_X_le])),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_succ_succ, pow_add, coeff_X]

/-- The sequence `q ^ n` is killed by `Q E - q Q`, a leading coefficient that depends on `n`. -/
theorem geometric_scaled (q : R) :
    IsRecursion q (fun n => q ^ n) (C X * X - C (C q * X)) := fun n => by
  dsimp only
  rw [Polynomial.sum_over_range' _ (fun i => by simp) 2
    ((natDegree_sub_le _ _).trans_lt (max_lt_iff.2
      ⟨((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt one_lt_two, (natDegree_C _).trans_lt two_pos⟩)),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, coeff_X, coeff_C]
  ring

/-- The zero polynomial is a recursion of every sequence. -/
theorem zero (q : R) (f : ℕ → M) : IsRecursion q f 0 := fun n => by simp

/-- The constant sequence one is not killed by `E - Q` at `q = 2`. -/
theorem not_one : ¬ IsRecursion (2 : ℤ) (fun _ => (1 : ℤ)) (X - C X) := fun h => by
  have h1 := h 1
  rw [Polynomial.sum_over_range' _ (fun i => by simp) 2
    ((natDegree_sub_le _ _).trans_lt (by simp)),
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp [coeff_X] at h1

end QHolonomic.RecursionPolynomialSanity

end
