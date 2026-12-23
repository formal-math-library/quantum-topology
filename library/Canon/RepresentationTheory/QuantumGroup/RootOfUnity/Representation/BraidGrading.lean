import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.RootLatticeGrading


noncomputable section

open scoped DirectSum Matrix

namespace QuantumGroup.DrinfeldJimbo

section Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {i : ι}

omit [Fintype ι] in
theorem one_matrix_row (i : ι) : (1 : Matrix ι ι ℤ) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

omit [DecidableEq ι] in
theorem dvd_two_mul_vecMul (hdvd : ∀ j, A i i ∣ 2 * A j i) (μ : ι → ℤ) :
    A i i ∣ 2 * (μ ᵥ* A) i := by
  have h : 2 * (μ ᵥ* A) i = ∑ j, μ j * (2 * A j i) := by
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hdvd j) _

theorem simpleReflection_gram_add (hdvd : ∀ j, A i i ∣ 2 * A j i) (μ ν : ι → ℤ) :
    simpleReflection A A 1 i (μ + ν) =
      simpleReflection A A 1 i μ + simpleReflection A A 1 i ν := by
  simp only [simpleReflection, Matrix.add_vecMul, Pi.add_apply, mul_add,
    Int.add_ediv_of_dvd_left (dvd_two_mul_vecMul hdvd μ), add_smul]
  abel

theorem simpleReflection_gram_zero : simpleReflection A A 1 i 0 = 0 := by
  simp [simpleReflection]

theorem simpleReflection_gram_neg (hdvd : ∀ j, A i i ∣ 2 * A j i) (μ : ι → ℤ) :
    simpleReflection A A 1 i (-μ) = -simpleReflection A A 1 i μ :=
  (AddMonoidHom.mk' (simpleReflection A A 1 i) (simpleReflection_gram_add hdvd)).map_neg μ

theorem simpleReflection_gram_single_self (hA : A i i ≠ 0) :
    simpleReflection A A 1 i (Pi.single i 1) = -Pi.single i 1 := by
  have hv : (Pi.single i 1 ᵥ* A) i = A i i := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  simp only [simpleReflection, hv, Int.mul_ediv_cancel _ hA, one_matrix_row, two_smul]
  abel

theorem simpleReflection_gram_single (hsymm : A.IsSymm) (j : ι) :
    simpleReflection A A 1 i (Pi.single j 1) =
      Pi.single j 1 - (2 * A i j / A i i) • Pi.single i 1 := by
  have hv : (Pi.single j 1 ᵥ* A) i = A i j := by
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hsymm.apply i j
  simp only [simpleReflection, hv, one_matrix_row]

theorem simpleReflection_gram_involutive (hA : A i i ≠ 0) (hdvd : ∀ j, A i i ∣ 2 * A j i)
    (μ : ι → ℤ) : simpleReflection A A 1 i (simpleReflection A A 1 i μ) = μ := by
  let s : (ι → ℤ) →+ (ι → ℤ) :=
    AddMonoidHom.mk' (simpleReflection A A 1 i) (simpleReflection_gram_add hdvd)
  have h1 : simpleReflection A A 1 i μ = μ - (2 * (μ ᵥ* A) i / A i i) • Pi.single i 1 := by
    simp only [simpleReflection, one_matrix_row]
  have h2 : s (s μ) = μ := by
    have h3 : s μ = μ - (2 * (μ ᵥ* A) i / A i i) • Pi.single i 1 := h1
    rw [h3, map_sub, map_zsmul]
    show simpleReflection A A 1 i μ - _ • simpleReflection A A 1 i (Pi.single i 1) = μ
    rw [simpleReflection_gram_single_self hA, h1, smul_neg, sub_neg_eq_add, sub_add_cancel]
  exact h2

end Reflection

section Shift

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
  {i : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem braidExponent_eq {j : ι} (hA0 : 0 < A i i) (hdvd : A i i ∣ 2 * A i j)
    (hneg : A i j ≤ 0) : (braidExponent A i j : ℤ) = -(2 * A i j / A i i) := by
  obtain ⟨q, hq⟩ := hdvd
  have hq' : 2 * A i j / A i i = q := by rw [hq, Int.mul_ediv_cancel_left _ hA0.ne']
  have hq0 : q ≤ 0 := by nlinarith
  rw [braidExponent, hq', Int.toNat_of_nonneg (by omega)]

end Shift

end QuantumGroup.DrinfeldJimbo
