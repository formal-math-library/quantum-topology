import Canon.Other.Proofs.QuantumGroup.Unrolled.RMatrix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Identities of the R-matrix of the unrolled quantum group

The recursion of the coefficients, the commutators of a generator with powers of the other, and
the relations between the finite sum of the R-matrix and the two coproducts.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

omit [r.AtLeastTwo] in
@[simp] lemma rMatrixCoeff_zero : rMatrixCoeff r 0 = 1 := by simp [rMatrixCoeff]

lemma rMatrixCoeff_succ {n : ℕ} (hn : n + 1 < r) :
    rMatrixCoeff r (n + 1) * qNat (qRoot r) (n + 1) =
      qPow r n * qBracket r 1 * rMatrixCoeff r n := by
  have h₁ := qBracket_one_mul_qNat (r := r) (n + 1)
  have h₂ : qBracket r (n + 1 : ℕ) ≠ 0 := qBracket_natCast_ne_zero n.succ_pos hn
  have h₃ : qBracket r 1 ≠ 0 := qBracket_one_ne_zero
  have h₄ : ∏ j ∈ Finset.range n, qBracket r (j + 1 : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj =>
      qBracket_natCast_ne_zero j.succ_pos (by have := Finset.mem_range.1 hj; omega)
  have h₅ : qPow r (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) / 2) =
      qPow r n * qPow r (n * (n - 1) / 2) := by
    rw [← qPow_add]; congr 1; push_cast; ring
  have h₆ : qNat (qRoot r) (n + 1) = qBracket r (n + 1 : ℕ) / qBracket r 1 :=
    (eq_div_iff h₃).2 (by rw [mul_comm]; exact h₁)
  rw [rMatrixCoeff, rMatrixCoeff, Finset.prod_range_succ, h₅, h₆, show 2 * (n + 1) = 2 * n + 2
    by ring, pow_add]
  field_simp

omit [r.AtLeastTwo] in
lemma K_mul_F_pow' (n : ℕ) : (K : UnrolledQuantumGroup.Carrier r) * F ^ n =
    qPow r (-2 * n) • (F ^ n * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
      ← qPow_add, ← mul_assoc]
    congr 2; push_cast; ring

omit [r.AtLeastTwo] in
lemma Kinv_mul_F_pow (n : ℕ) : (Kinv : UnrolledQuantumGroup.Carrier r) * F ^ n =
    qPow r (2 * n) • (F ^ n * Kinv) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, Kinv_mul_F, mul_smul_comm,
      smul_smul, ← qPow_add, ← mul_assoc]
    congr 2; push_cast; ring

omit [r.AtLeastTwo] in
lemma K_mul_E_pow (n : ℕ) : (K : UnrolledQuantumGroup.Carrier r) * E ^ n =
    qPow r (2 * n) • (E ^ n * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
      ← qPow_add, ← mul_assoc]
    congr 2; push_cast; ring

omit [r.AtLeastTwo] in
lemma Kinv_mul_E_pow (n : ℕ) : (Kinv : UnrolledQuantumGroup.Carrier r) * E ^ n =
    qPow r (-2 * n) • (E ^ n * Kinv) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, Kinv_mul_E, mul_smul_comm,
      smul_smul, ← qPow_add, ← mul_assoc]
    congr 2; push_cast; ring

omit [r.AtLeastTwo] in
lemma qNat_qRoot_succ (n : ℕ) : qNat (qRoot r) (n + 2) =
    qPow r 1 * qNat (qRoot r) (n + 1) + qPow r (-(n + 1 : ℕ)) := by
  rw [show n + 2 = n + 1 + 1 by ring, qNat_add, qRoot_zpow, qRoot_zpow, qNat_one, mul_one]
  simp

omit [r.AtLeastTwo] in
lemma qNat_qRoot_succ' (n : ℕ) : qNat (qRoot r) (n + 2) =
    qPow r (-1) * qNat (qRoot r) (n + 1) + qPow r (n + 1 : ℕ) := by
  rw [show n + 2 = 1 + (n + 1) by ring, qNat_add, qRoot_zpow, qRoot_zpow, qNat_one, mul_one,
    add_comm]
  simp

omit [r.AtLeastTwo] in
/-- `E F^(n+1) = F^(n+1) E + [n+1]/{1} F^n (q^(-n) K - q^n K⁻¹)`. -/
lemma E_mul_F_pow : ∀ n : ℕ, (E : UnrolledQuantumGroup.Carrier r) * F ^ (n + 1) = F ^ (n + 1) * E +
    (qNat (qRoot r) (n + 1) / qBracket r 1) •
      (qPow r (-n) • (F ^ n * K) - qPow r n • (F ^ n * Kinv))
  | 0 => by simp [qNat_one, E_mul_F]
  | n + 1 => by
    have e : (E : UnrolledQuantumGroup.Carrier r) * F ^ (n + 1 + 1) = E * F ^ (n + 1) * F := by
      rw [pow_succ _ (n + 1), mul_assoc]
    rw [e, E_mul_F_pow n]
    simp only [add_mul, smul_mul_assoc, sub_mul, mul_assoc, E_mul_F, K_mul_F, Kinv_mul_F,
      mul_add, mul_sub, mul_smul_comm]
    simp only [← mul_assoc, ← pow_succ]
    match_scalars
    · ring
    · rw [show n + 1 + 1 = n + 2 from rfl, qNat_qRoot_succ' (r := r) n,
        show ((n + 1 : ℕ) : ℂ) = 1 + (n : ℂ) by push_cast; ring,
        show (-((n : ℂ) + 1)) = -1 + -(n : ℂ) by ring, qPow_add, qPow_add,
        show qPow r (-2) = qPow r (-1) * qPow r (-1) by rw [← qPow_add]; norm_num]
      linear_combination (-(qBracket r 1)⁻¹ * qPow r (-1) * qPow r 1) * qPow_mul_neg r (n : ℂ) -
        (qBracket r 1)⁻¹ * qPow_mul_neg r 1
    · rw [show n + 1 + 1 = n + 2 from rfl, qNat_qRoot_succ (r := r) n,
        show ((n + 1 : ℕ) : ℂ) = 1 + (n : ℂ) by push_cast; ring,
        show ((n : ℂ) + 1) = 1 + (n : ℂ) by ring,
        show (-(1 + (n : ℂ))) = -1 + -(n : ℂ) by ring, qPow_add, qPow_add,
        show qPow r 2 = qPow r 1 * qPow r 1 by rw [← qPow_add]; norm_num]
      linear_combination ((qBracket r 1)⁻¹ * qPow r (-1) * qPow r 1) * qPow_mul_neg r (n : ℂ) +
        (qBracket r 1)⁻¹ * qPow_mul_neg r 1

omit [r.AtLeastTwo] in
/-- `F E^(n+1) = E^(n+1) F - [n+1]/{1} E^n (q^n K - q^(-n) K⁻¹)`. -/
lemma F_mul_E_pow : ∀ n : ℕ, (F : UnrolledQuantumGroup.Carrier r) * E ^ (n + 1) = E ^ (n + 1) * F -
    (qNat (qRoot r) (n + 1) / qBracket r 1) •
      (qPow r n • (E ^ n * K) - qPow r (-n) • (E ^ n * Kinv))
  | 0 => by simp [qNat_one, E_mul_F]
  | n + 1 => by
    have e : (F : UnrolledQuantumGroup.Carrier r) * E ^ (n + 1 + 1) = F * E ^ (n + 1) * E := by
      rw [pow_succ _ (n + 1), mul_assoc]
    have hFE : (F : UnrolledQuantumGroup.Carrier r) * E = E * F - (qBracket r 1)⁻¹ •
      (K - Kinv) := by
      rw [E_mul_F, add_sub_cancel_right]
    rw [e, F_mul_E_pow n]
    simp only [sub_mul, smul_mul_assoc, mul_assoc, hFE, K_mul_E, Kinv_mul_E, mul_sub,
      mul_smul_comm]
    simp only [← mul_assoc, ← pow_succ]
    match_scalars
    · ring
    · rw [show n + 1 + 1 = n + 2 from rfl, qNat_qRoot_succ (r := r) n,
        show ((n + 1 : ℕ) : ℂ) = 1 + (n : ℂ) by push_cast; ring,
        show ((n : ℂ) + 1) = 1 + (n : ℂ) by ring,
        show (-(1 + (n : ℂ))) = -1 + -(n : ℂ) by ring, qPow_add, qPow_add,
        show qPow r 2 = qPow r 1 * qPow r 1 by rw [← qPow_add]; norm_num]
      linear_combination ((qBracket r 1)⁻¹ * qPow r (-1) * qPow r 1) * qPow_mul_neg r (n : ℂ) +
        (qBracket r 1)⁻¹ * qPow_mul_neg r 1
    · rw [show n + 1 + 1 = n + 2 from rfl, qNat_qRoot_succ' (r := r) n,
        show ((n + 1 : ℕ) : ℂ) = 1 + (n : ℂ) by push_cast; ring,
        show (-((n : ℂ) + 1)) = -1 + -(n : ℂ) by ring, qPow_add, qPow_add,
        show qPow r (-2) = qPow r (-1) * qPow r (-1) by rw [← qPow_add]; norm_num]
      linear_combination (-(qBracket r 1)⁻¹ * qPow r (-1) * qPow r 1) * qPow_mul_neg r (n : ℂ) -
        (qBracket r 1)⁻¹ * qPow_mul_neg r 1

/-- The recursion of the coefficients, divided by `{1}`. -/
lemma rMatrixCoeff_succ' {n : ℕ} (hn : n + 1 < r) :
    rMatrixCoeff r (n + 1) * (qNat (qRoot r) (n + 1) / qBracket r 1) =
      qPow r n * rMatrixCoeff r n := by
  rw [← mul_div_assoc, rMatrixCoeff_succ hn, mul_right_comm,
    mul_div_cancel_right₀ _ qBracket_one_ne_zero]

/-- The finite sum of the R-matrix exchanges the two coproducts of `E`, up to the conjugation by
`q^(H ⊗ H / 2)`. -/
lemma rMatrixSum_mul_comul_E :
    rMatrixSum r * ((1 : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] E + E ⊗ₜ[ℂ] K) =
      ((1 : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] E + E ⊗ₜ[ℂ] Kinv) * rMatrixSum r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  simp only [rMatrixSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_add,
    add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ, ← pow_succ',
    smul_add, Finset.sum_add_distrib]
  rw [← sub_eq_zero, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ _ m]
  simp only [E_pow, TensorProduct.zero_tmul, smul_zero, add_zero, pow_zero, mul_one,
    one_mul, sub_self, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn' : n + 1 < m + 1 := by have := Finset.mem_range.1 hn; omega
  rw [E_mul_F_pow, Kinv_mul_F_pow]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_add,
    smul_sub, smul_smul]
  have hc := rMatrixCoeff_succ' hn'
  have h2 : qPow (m + 1) (2 * n) = qPow (m + 1) n * qPow (m + 1) n := by
    rw [← qPow_add]; congr 1; ring
  match_scalars
  · ring
  · linear_combination -qPow (m + 1) (-(n : ℂ)) * hc -
      rMatrixCoeff (m + 1) n * qPow_mul_neg (m + 1) (n : ℂ)
  · rw [h2]; linear_combination qPow (m + 1) n * hc

/-- The finite sum of the R-matrix exchanges the two coproducts of `F`, up to the conjugation by
`q^(H ⊗ H / 2)`. -/
lemma rMatrixSum_mul_comul_F :
    rMatrixSum r * ((Kinv : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] F + F ⊗ₜ[ℂ] 1) =
      ((K : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] F + F ⊗ₜ[ℂ] 1) * rMatrixSum r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  simp only [rMatrixSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_add,
    add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ, ← pow_succ',
    smul_add, Finset.sum_add_distrib]
  rw [← sub_eq_zero, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ _ m, Finset.sum_range_succ']
  simp only [F_pow, TensorProduct.tmul_zero, smul_zero, add_zero, pow_zero, mul_one,
    one_mul, sub_self, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn' : n + 1 < m + 1 := by have := Finset.mem_range.1 hn; omega
  rw [F_mul_E_pow, K_mul_E_pow]
  simp only [TensorProduct.sub_tmul, TensorProduct.smul_tmul', smul_sub, smul_smul]
  simp only [← TensorProduct.smul_tmul']
  have hc := rMatrixCoeff_succ' hn'
  have h2 : qPow (m + 1) (2 * n) = qPow (m + 1) n * qPow (m + 1) n := by
    rw [← qPow_add]; congr 1; ring
  match_scalars
  · linear_combination -qPow (m + 1) (-(n : ℂ)) * hc -
      rMatrixCoeff (m + 1) n * qPow_mul_neg (m + 1) (n : ℂ)
  · rw [h2]; linear_combination qPow (m + 1) n * hc
  · ring

omit [r.AtLeastTwo] in
lemma H_mul_E_pow (n : ℕ) : (H : UnrolledQuantumGroup.Carrier r) * E ^ n =
    E ^ n * H + (2 * n : ℂ) • E ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, H_mul_E, mul_add, ← mul_assoc,
      smul_mul_assoc, mul_smul_comm]
    push_cast
    module

omit [r.AtLeastTwo] in
lemma H_mul_F_pow (n : ℕ) : (H : UnrolledQuantumGroup.Carrier r) * F ^ n =
    F ^ n * H - (2 * n : ℂ) • F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, H_mul_F, mul_sub, ← mul_assoc,
      smul_mul_assoc, mul_smul_comm]
    push_cast
    module

omit [r.AtLeastTwo] in
lemma commute_rMatrixSum_K :
    Commute ((K : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] K) (rMatrixSum r) := by
  refine Commute.sum_right _ _ _ fun n _ => Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E_pow, K_mul_F_pow',
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← qPow_add,
    show (-2 * (n : ℂ)) + 2 * n = 0 by ring, qPow_zero, one_smul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [r.AtLeastTwo] in
lemma commute_rMatrixSum_Kinv :
    Commute ((Kinv : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] Kinv) (rMatrixSum r) := by
  refine Commute.sum_right _ _ _ fun n _ => Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_E_pow, Kinv_mul_F_pow,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← qPow_add,
    show (2 * (n : ℂ)) + -2 * n = 0 by ring, qPow_zero, one_smul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [r.AtLeastTwo] in
lemma commute_rMatrixSum_H :
    Commute ((H : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] 1 + (1 : UnrolledQuantumGroup.Carrier r)
      ⊗ₜ[ℂ] H)
      (rMatrixSum r) := by
  refine Commute.sum_right _ _ _ fun n _ => Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, H_mul_E_pow, H_mul_F_pow, one_mul, one_mul, mul_one,
    mul_one, TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  module

/-- The finite sum of the R-matrix is invertible: it is `1` plus a nilpotent element. -/
lemma isUnit_rMatrixSum : IsUnit (rMatrixSum r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  set N : UnrolledQuantumGroup.Carrier (m + 1) ⊗[ℂ] UnrolledQuantumGroup.Carrier (m + 1) :=
    (E : UnrolledQuantumGroup.Carrier (m + 1)) ⊗ₜ[ℂ] (F : UnrolledQuantumGroup.Carrier (m + 1))
  have hN : IsNilpotent N := ⟨m + 1, by simp [N, Algebra.TensorProduct.tmul_pow]⟩
  set P := ∑ n ∈ Finset.range m, rMatrixCoeff (m + 1) (n + 1) • N ^ n
  have hS : rMatrixSum (m + 1) = N * P + 1 := by
    rw [rMatrixSum, Finset.sum_range_succ', rMatrixCoeff_zero, one_smul, pow_zero, pow_zero,
      ← Algebra.TensorProduct.one_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, ← pow_succ', Algebra.TensorProduct.tmul_pow]
  rw [hS]
  refine IsNilpotent.isUnit_add_one (Commute.isNilpotent_mul_right ?_ hN)
  exact Commute.sum_right _ _ _ fun n _ => ((Commute.refl N).pow_right n).smul_right _

end Canon.UnrolledQuantumGroup
