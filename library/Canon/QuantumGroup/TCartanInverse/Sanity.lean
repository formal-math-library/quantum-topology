import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.TCartanInverse
import Mathlib.Tactic

/-!
# Tests of the inverse of the `T`-Cartan matrix

For `A₁`, `A₂` and `B₂` the pairs are `(2, 1)`, `(3, (T + T⁻¹, 1; 1, T + T⁻¹))` and
`(6, [3]_T (T² + T⁻², 1; 1, 1))`: `l` is the lacing number times the dual Coxeter number. In
general `l` determines the matrix, which is symmetric and does not change under `T ↦ T⁻¹`.
-/

namespace QuantumGroup

namespace TCartanInverseSanity

open LaurentPolynomial CartanDatum

/-- The symmetrised matrices of `A₁`, `A₂` and `B₂`. -/
theorem pairing_values :
    (typeA 1).pairing 0 0 = 2 ∧ (∀ i j, (typeA 2).pairing i j = if i = j then 2 else -1) ∧
      typeB2.pairing 0 0 = 2 ∧ typeB2.pairing 0 1 = -2 ∧ typeB2.pairing 1 0 = -2 ∧
      typeB2.pairing 1 1 = 4 := by
  decide

/-- Value: for `A₁` the pair `(2, 1)`, as `[2]_T⁻¹ = 1 / [2]_T`. -/
theorem isTCartanInverse_A1 : IsTCartanInverse (typeA 1) 2 (fun _ _ => 1) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  fin_cases i; fin_cases k
  simp [pairing_values.1]

/-- Another pair for `A₁`: `l` may be any multiple of `2`. -/
theorem isTCartanInverse_A1_four :
    IsTCartanInverse (typeA 1) 4 (fun _ _ => T 2 + T (-2)) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  fin_cases i; fin_cases k
  simp only [Fin.zero_eta, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    pairing_values.1, add_mul, mul_sub, ← T_add, if_true]
  norm_num
  abel

/-- Value: for `A₂` the pair with `l = 3`. -/
theorem isTCartanInverse_A2 :
    IsTCartanInverse (typeA 2) 3 (fun i j => if i = j then T 1 + T (-1) else 1) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.sum_univ_two, pairing_values.2.1, Fin.zero_eta, Fin.mk_one, if_true, zero_ne_one,
      one_ne_zero, if_false, add_mul, mul_sub, ← T_add, one_mul] <;>
    norm_num <;> abel

/-- Value: for `B₂`, with the symmetrisers `(1, 2)`, the pair with `l = 6`. -/
theorem isTCartanInverse_B2 :
    IsTCartanInverse typeB2 6
      (fun i j => (T 2 + 1 + T (-2)) * if i = 0 ∧ j = 0 then T 2 + T (-2) else 1) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  obtain ⟨-, -, h00, h01, h10, h11⟩ := pairing_values
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, and_self, and_false, false_and, if_true, if_false, add_mul, mul_add, mul_sub,
      ← T_add, one_mul, mul_one] <;>
    norm_num <;> abel

/-- Non-example: `0` and `l = 0` are not allowed, and for `A₁` the pair `(1, 1)` is none. -/
theorem not_isTCartanInverse_A1 :
    ¬ IsTCartanInverse (typeA 1) 0 (fun _ _ => 0) ∧
      ¬ IsTCartanInverse (typeA 1) 1 (fun _ _ => 1) := by
  refine ⟨fun h => lt_irrefl 0 h.1, fun h => ?_⟩
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 2) (h.2 0 0)
  simp [pairing_values.1] at h1

/-- Non-example: the identity is not an inverse for `A₂`, whose matrix is not diagonal. -/
theorem not_isTCartanInverse_A2_one :
    ¬ IsTCartanInverse (typeA 2) 2 (fun i j => if i = j then 1 else 0) := by
  intro h
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) (h.2 0 1)
  simp [pairing_values.2.1] at h1

/-- Property: at `T = 1` the matrix `c` is `l` times the inverse of `(d_i a_{ij})`, so it inverts
it over `ℚ`. -/
theorem isTCartanInverse_eval_one {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (h : IsTCartanInverse C l c) (i k : I) :
    ∑ j, (c i j).coeff.sum (fun _ a => a) * C.pairing j k = if i = k then (l : ℤ) else 0 := by
  let D : LaurentPolynomial ℤ →+ ℤ := AddMonoidHom.mk' (fun p => p.coeff.sum fun n a => a * n)
    fun p q => by
      rw [AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have hT : ∀ a n : ℤ, D (LaurentPolynomial.C a * T n) = a * n := fun a n => by
    rw [show D (LaurentPolynomial.C a * T n) =
      (LaurentPolynomial.C a * T n).coeff.sum (fun n a => a * n) from rfl, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
  have key : ∀ (p : LaurentPolynomial ℤ) (n : ℤ),
      D (p * (T n - T (-n))) = 2 * ((p.coeff.sum fun _ a => a) * n) := by
    intro p n
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_mul, map_add, hp, hq, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      ring
    | C_mul_T m a =>
      rw [mul_sub, mul_assoc, mul_assoc, ← T_add, ← T_add, map_sub, hT, hT, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
      ring
  have h1 := congrArg D (h.2 i k)
  rw [map_sum] at h1
  simp only [key, ← Finset.mul_sum] at h1
  split_ifs at h1 ⊢
  · have h2 := hT 1 (l : ℤ)
    have h3 := hT 1 (-(l : ℤ))
    simp at h2 h3
    rw [map_sub, h2, h3] at h1
    linarith
  · rw [map_zero] at h1
    linarith

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ}
  {c c' : I → I → LaurentPolynomial ℤ}

/-- The matrix of the definition in terms of matrices: `c` times `(T ^ b - T ^ (-b))` is scalar. -/
theorem mul_eq_scalar (h : IsTCartanInverse C l c) :
    Matrix.of c * Matrix.of (fun j k => T (C.pairing j k) - T (-C.pairing j k)) =
      Matrix.scalar I (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) := by
  ext1 i k
  rw [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  exact h.2 i k

/-- `T ^ l - T ^ (-l)` is not zero for positive `l`. -/
theorem T_sub_T_ne_zero (h : 0 < l) : (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) ≠ 0 := by
  intro e
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff l) e
  simp at h1
  omega

/-- Source property: `l` determines the matrix `C(T)`, which is `[l]_T B(T)⁻¹`. -/
theorem isTCartanInverse_unique (h : IsTCartanInverse C l c) (h' : IsTCartanInverse C l c') :
    c = c' := by
  have hs := T_sub_T_ne_zero h.1
  set M : Matrix I I (LaurentPolynomial ℤ) :=
    Matrix.of fun j k => T (C.pairing j k) - T (-C.pairing j k) with hM
  have hd : M.det ≠ 0 := fun e => by
    have h1 := congrArg Matrix.det (mul_eq_scalar h)
    rw [Matrix.det_mul, ← hM, e, mul_zero, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const] at h1
    exact pow_ne_zero _ hs h1.symm
  have h2 : (Matrix.of c - Matrix.of c') * M = 0 := by
    rw [sub_mul, mul_eq_scalar h, mul_eq_scalar h', sub_self]
  have h3 := congrArg (· * M.adjugate) h2
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, zero_mul, Matrix.mul_smul, mul_one,
    smul_eq_zero, hd, false_or, sub_eq_zero] at h3
  exact Matrix.of.injective h3

/-- Source property: `C(T)` is symmetric. -/
theorem isTCartanInverse_symm (h : IsTCartanInverse C l c) (i j : I) : c i j = c j i := by
  set M : Matrix I I (LaurentPolynomial ℤ) :=
    Matrix.of fun j k => T (C.pairing j k) - T (-C.pairing j k) with hM
  have hMt : M.transpose = M := by
    ext1 i j
    have e : C.pairing j i = C.pairing i j := C.symm j i
    simp only [hM, Matrix.transpose_apply, Matrix.of_apply, e]
  have h1 := mul_eq_scalar h
  rw [← hM] at h1
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, hMt, Matrix.scalar_apply, Matrix.diagonal_transpose] at h2
  have h3 : Matrix.of c * (M * (Matrix.of c).transpose) =
      (Matrix.of c * M) * (Matrix.of c).transpose := (Matrix.mul_assoc _ _ _).symm
  rw [h2, h1, Matrix.scalar_apply] at h3
  have h4 := congrFun (congrFun h3 i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h4
  exact mul_left_cancel₀ (T_sub_T_ne_zero h.1) h4

/-- Source property: `C(T)` does not change under `T ↦ T⁻¹`. -/
theorem isTCartanInverse_invert (h : IsTCartanInverse C l c) (i j : I) :
    invert (c i j) = c i j := by
  refine congrFun (congrFun (isTCartanInverse_unique (c := fun i j => invert (c i j))
    ⟨h.1, fun i k => ?_⟩ h) i) j
  have h1 := congrArg invert (h.2 i k)
  rw [map_sum] at h1
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h1.trans ?_)
  · simp only [map_mul, map_sub, invert_T, neg_neg]
    ring
  · split_ifs <;> simp

end General

end TCartanInverseSanity

end QuantumGroup
