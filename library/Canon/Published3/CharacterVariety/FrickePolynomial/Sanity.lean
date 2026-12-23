import Canon.Published3.CharacterVariety.FrickePolynomial
import Canon.Lemmas.CharacterVariety.SkeinFreeTwo
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Tests for the Fricke polynomial

The polynomial gives the trace of a commutator in `SL₂` of every commutative ring. For the free
group on `a` and `b`, whose universal character ring is the polynomial ring in the traces of `a`,
`b` and `a b`, it is the trace of `a b a⁻¹ b⁻¹`, which determines it. It is symmetric. Its value is
`2` exactly for the pairs of complex matrices with a common eigenvector; for the matrices of the
quaternion group it is `-2`.
-/

namespace Published3.FrickePolynomial.Sanity

open MvPolynomial CharacterVariety Matrix

/-- The class of a commutator in the skein algebra of a group. -/
private theorem class_commutator {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] (γ δ : Γ) :
    GroupSkeinAlgebra.of R (γ * δ * γ⁻¹ * δ⁻¹)
      = aeval ![GroupSkeinAlgebra.of R γ, GroupSkeinAlgebra.of R δ, GroupSkeinAlgebra.of R (γ * δ)]
          (frickePolynomial R) := by
  have h1 := GroupSkeinAlgebra.of_mul_of (R := R) (γ * δ * γ⁻¹) δ
  have h2 := GroupSkeinAlgebra.of_mul_of (R := R) (γ * δ) (γ⁻¹ * δ)
  have h3 := GroupSkeinAlgebra.of_mul_of (R := R) δ γ
  have h4 := GroupSkeinAlgebra.of_mul_of (R := R) γ γ
  have e1 : GroupSkeinAlgebra.of R (γ * δ * γ⁻¹) = GroupSkeinAlgebra.of R δ :=
    GroupSkeinAlgebra.of_conj δ γ
  have e2 : γ * δ * (γ⁻¹ * δ)⁻¹ = γ * γ := by group
  have e3 : GroupSkeinAlgebra.of R (δ * γ⁻¹) = GroupSkeinAlgebra.of R (γ⁻¹ * δ) :=
    GroupSkeinAlgebra.of_mul_comm _ _
  have e4 : GroupSkeinAlgebra.of R (δ * γ) = GroupSkeinAlgebra.of R (γ * δ) :=
    GroupSkeinAlgebra.of_mul_comm _ _
  have e5 : γ * δ * γ⁻¹ * δ = γ * δ * (γ⁻¹ * δ) := by group
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, e4] at h3
  rw [mul_inv_cancel, GroupSkeinAlgebra.of_one] at h4
  rw [e5] at h1
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat,
    cons_val_zero, cons_val_one, cons_val]
  linear_combination -h1 + h2 - h4 + GroupSkeinAlgebra.of R (γ * δ) * h3

/-- Property. In `SL₂` of every commutative ring the polynomial gives the trace of the commutator
`A B A⁻¹ B⁻¹` in terms of the traces of `A`, `B` and `A B`. -/
theorem trace_commutator {R : Type*} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R).1
      = aeval ![A.1.trace, B.1.trace, (A * B).1.trace] (frickePolynomial R) := by
  have h := congrArg (GroupSkeinAlgebra.traceHom (R := R)
    (MonoidHom.id (SpecialLinearGroup (Fin 2) R))) (class_commutator (R := R) A B)
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat,
    cons_val_zero, cons_val_one, cons_val, GroupSkeinAlgebra.traceHom_of, MonoidHom.id_apply] at h ⊢
  exact h

/-- Property. The universal character ring of the free group on `a` and `b` is the polynomial ring
in the traces of `a`, `b` and `a b`; the trace of `a b a⁻¹ b⁻¹` is the Fricke polynomial in them. So
it is the only polynomial that gives the trace of a commutator. -/
theorem trace_commutator_free_group (k : Type*) [Field k] [CharZero k] :
    CharRing.frickeEquiv k (CharRing.tr k (FreeGroup (Fin 2))
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹))
      = frickePolynomial k := by
  rw [CharRing.frickeEquiv_tr, class_commutator]
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat,
    cons_val_zero, cons_val_one, cons_val, GroupSkeinAlgebra.frickeEquiv_of_zero,
    GroupSkeinAlgebra.frickeEquiv_of_one, GroupSkeinAlgebra.frickeEquiv_of_mul]

/-- Property. The polynomial is symmetric in its three variables. -/
theorem rename_perm (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    rename σ (frickePolynomial R) = frickePolynomial R := by
  have hs : ∑ i, X (R := R) (σ i) ^ 2 = ∑ i, X i ^ 2 :=
    Equiv.sum_comp σ fun i => X (R := R) i ^ 2
  have hp : ∏ i, X (R := R) (σ i) = ∏ i, X i := Equiv.prod_comp σ fun i => X (R := R) i
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at hp
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, rename_X, map_ofNat]
  rw [hs, hp]

/-- Example. The matrices `i` and `j` of the quaternion group have traces `0`, as has their product;
their commutator is minus the identity, of trace `-2`. -/
theorem quaternion_group :
    aeval ![0, 0, 0] (frickePolynomial ℂ) = (-2 : ℂ) ∧
      ∃ A B : SpecialLinearGroup (Fin 2) ℂ, A.1.trace = 0 ∧ B.1.trace = 0 ∧ (A * B).1.trace = 0 ∧
        A * B * A⁻¹ * B⁻¹ = -1 := by
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) ℂ, A.1 = !![Complex.I, 0; 0, -Complex.I] :=
    ⟨⟨_, by simp [det_fin_two]⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : SpecialLinearGroup (Fin 2) ℂ, B.1 = !![0, 1; -1, 0] :=
    ⟨⟨_, by simp [det_fin_two]⟩, rfl⟩
  refine ⟨by simp [frickePolynomial], A, B, ?_, ?_, ?_, Subtype.ext ?_⟩
  · simp [hA, trace_fin_two]
  · simp [hB, trace_fin_two]
  · rw [SpecialLinearGroup.coe_mul, hA, hB]
    simp [trace_fin_two]
  · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, hA, hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- A non-zero vector is an eigenvector of `M` when `M v` and `v` are proportional. -/
private theorem exists_eigenvalue_iff (M : Matrix (Fin 2) (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (∃ c : ℂ, M *ᵥ v = c • v) ↔
      (M 0 0 * v 0 + M 0 1 * v 1) * v 1 = (M 1 0 * v 0 + M 1 1 * v 1) * v 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
    rw [h0, h1]
    ring
  · intro h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      refine ⟨(M 1 0 * v 0 + M 1 1 * v 1) / v 1, funext fun i => ?_⟩
      fin_cases i
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        field_simp
        simp only [Fin.zero_eta]
        linear_combination h
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp [h1]
    · refine ⟨(M 0 0 * v 0 + M 0 1 * v 1) / v 0, funext fun i => ?_⟩
      fin_cases i
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp [h0]
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        field_simp
        simp only [Fin.mk_one]
        linear_combination -h

/-- Every complex `2 × 2` matrix has an eigenvector. -/
private theorem exists_eigenvector (M : Matrix (Fin 2) (Fin 2) ℂ) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    (M 0 0 * v 0 + M 0 1 * v 1) * v 1 = (M 1 0 * v 0 + M 1 1 * v 1) * v 0 := by
  by_cases h : M 1 0 = 0
  · exact ⟨![1, 0], fun h => by simpa using congrFun h 0, by simp [h]⟩
  · obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (b := M 1 1 - M 0 0) (c := -M 0 1) h
      (IsAlgClosed.exists_eq_mul_self _)
    refine ⟨![t, 1], fun h => by simpa using congrFun h 1, ?_⟩
    simp only [cons_val_zero, cons_val_one]
    linear_combination -ht

/-- Two complex `2 × 2` matrices have a common eigenvector when their commutator is singular. -/
private theorem exists_common_eigenvector (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (A * B - B * A).det = 0) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (A 0 0 * v 0 + A 0 1 * v 1) * v 1 = (A 1 0 * v 0 + A 1 1 * v 1) * v 0 ∧
      (B 0 0 * v 0 + B 0 1 * v 1) * v 1 = (B 1 0 * v 0 + B 1 1 * v 1) * v 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
  have hA := exists_eigenvector A
  have hB := exists_eigenvector B
  generalize A 0 0 = a at *
  generalize A 0 1 = b at *
  generalize A 1 0 = c at *
  generalize A 1 1 = d at *
  generalize B 0 0 = e at *
  generalize B 0 1 = f at *
  generalize B 1 0 = g at *
  generalize B 1 1 = k at *
  by_cases h1 : b * g - c * f = 0 ∧ c * (e - k) + g * (d - a) = 0
  · obtain ⟨h1, h1'⟩ := h1
    by_cases h2 : f * (a - d) + b * (k - e) = 0
    · by_cases h3 : b = 0 ∧ c = 0 ∧ a = d
      · obtain ⟨v, hv, hB⟩ := hB
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact ⟨v, hv, by ring, hB⟩
      · obtain ⟨v, hv, hA⟩ := hA
        refine ⟨v, hv, hA, ?_⟩
        by_cases hb : b = 0
        · by_cases hc : c = 0
          · have had : a - d ≠ 0 := fun h => h3 ⟨hb, hc, sub_eq_zero.1 h⟩
            refine mul_left_cancel₀ had ?_
            linear_combination (e - k) * hA + v 1 ^ 2 * h2 + v 0 ^ 2 * h1'
          · refine mul_left_cancel₀ hc ?_
            linear_combination g * hA + v 0 * v 1 * h1' - v 1 ^ 2 * h1
        · refine mul_left_cancel₀ hb ?_
          linear_combination f * hA - v 0 * v 1 * h2 - v 0 ^ 2 * h1
    · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_, ?_⟩
      · have hc : c = 0 := mul_right_cancel₀ h2 (by linear_combination (d - a) * h1 - b * h1')
        simp [hc]
      · have hg : g = 0 := mul_right_cancel₀ h2 (by linear_combination (k - e) * h1 - f * h1')
        simp [hg]
  · refine ⟨![b * g - c * f, c * (e - k) + g * (d - a)], fun h => h1 ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
    · simp only [cons_val_zero, cons_val_one]
      linear_combination c * h
    · simp only [cons_val_zero, cons_val_one]
      linear_combination g * h

/-- Property. Two matrices in `SL₂(ℂ)` have a common eigenvector exactly when the polynomial has the
value `2` at their traces, that is, when their commutator has trace `2`. -/
theorem value_two_iff_common_eigenvector (A B : SpecialLinearGroup (Fin 2) ℂ) :
    aeval ![A.1.trace, B.1.trace, (A * B).1.trace] (frickePolynomial ℂ) = 2 ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ a : ℂ, A.1 *ᵥ v = a • v) ∧ ∃ b : ℂ, B.1 *ᵥ v = b • v := by
  have hA := A.2
  have hB := B.2
  have hd : (A.1 * B.1 - B.1 * A.1).det
      = 2 - aeval ![A.1.trace, B.1.trace, (A * B).1.trace] (frickePolynomial ℂ) := by
    simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat,
      cons_val_zero, cons_val_one, cons_val, SpecialLinearGroup.coe_mul, det_fin_two, trace_fin_two,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hA hB ⊢
    linear_combination (4 * (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0) - (B.1 0 0 + B.1 1 1) ^ 2) * hA
      + (4 - (A.1 0 0 + A.1 1 1) ^ 2) * hB
  constructor
  · intro h
    obtain ⟨v, hv, h1, h2⟩ := exists_common_eigenvector A.1 B.1 (by rw [hd, h, sub_self])
    exact ⟨v, hv, (exists_eigenvalue_iff A.1 hv).2 h1, (exists_eigenvalue_iff B.1 hv).2 h2⟩
  · rintro ⟨v, hv, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have h0 : (A.1 * B.1 - B.1 * A.1) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb, mulVec_smul, mulVec_smul, ha,
        hb, smul_comm, sub_self]
    have h1 := exists_mulVec_eq_zero_iff.1 ⟨v, hv, h0⟩
    rw [hd] at h1
    exact (sub_eq_zero.1 h1).symm

end Published3.FrickePolynomial.Sanity
