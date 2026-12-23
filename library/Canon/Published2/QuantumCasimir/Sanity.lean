/-
Tests for the Casimir element of the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.StandardRep
import Canon.Lemmas.QuantumGroup.SmallSlTwoCasimir
import Canon.Published2.QuantumCasimir
import Canon.QuantumGroup.QuantumSlTwo.Hopf

/-!
# Tests for the quantum Casimir element

The element is central, acts by the expected scalar on highest weight vectors and on the standard
representation, is not a scalar itself, and maps to a multiple of the Casimir element of the small
quantum group.
-/

namespace Published2.QuantumCasimir.Sanity

open _root_.QuantumGroup _root_.QuantumGroup.QuantumSlTwo

variable {k : Type*} [Field k] (q : kˣ)

/-- `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem Kinv_mul_E : Kinv q * E q = ((q : k) ^ 2)⁻¹ • (E q * Kinv q) := by
  rw [E_mul_Kinv_eq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 q.ne_zero), one_smul]

/-- `K⁻¹ F = q² F K⁻¹`. -/
theorem Kinv_mul_F : Kinv q * F q = (q : k) ^ 2 • (F q * Kinv q) := by
  have h := congrArg (Kinv q * ·) (K_mul_F_mul_Kinv q)
  simp only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] at h
  rw [h, smul_smul, mul_comm, zpow_neg_two_mul_sq, one_smul]

/-- If `q = q⁻¹` then `q² = 1`. -/
theorem sq_eq_one {q : kˣ} (h : (q : k) - (q : k)⁻¹ = 0) : (q : k) ^ 2 = 1 := by
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h]
  exact mul_inv_cancel₀ q.ne_zero

/-- The Casimir element is central. -/
theorem commute_casimir (x : QuantumSlTwo q) : Commute (casimir q) x := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  have hKF : K q * F q = ((q : k) ^ 2)⁻¹ • (F q * K q) := by
    rw [K_mul_F, zpow_neg, zpow_ofNat]
  refine commute_of_generators q ?_ ?_ ?_ x
  · have hEFE : E q * (F q * E q) = F q * E q * E q + ((q : k) - (q : k)⁻¹)⁻¹ •
        ((q : k) ^ 2 • (E q * K q) - ((q : k) ^ 2)⁻¹ • (E q * Kinv q)) := by
      rw [← mul_assoc, show E q * F q = F q * E q + (E q * F q - F q * E q) by abel,
        E_mul_F_sub_F_mul_E, add_mul, smul_mul_assoc, sub_mul, K_mul_E, Kinv_mul_E]
    unfold Commute SemiconjBy casimir
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hEFE, K_mul_E, Kinv_mul_E]
    by_cases hd : (q : k) - (q : k)⁻¹ = 0
    · simp [hd, sq_eq_one hd]
    · match_scalars <;> field_simp <;> ring
  · have hFEF : F q * E q * F q = F q * (F q * E q) + ((q : k) - (q : k)⁻¹)⁻¹ •
        (F q * K q - F q * Kinv q) := by
      rw [mul_assoc, show E q * F q = F q * E q + (E q * F q - F q * E q) by abel,
        E_mul_F_sub_F_mul_E, mul_add, mul_smul_comm, mul_sub]
    unfold Commute SemiconjBy casimir
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hFEF, hKF, Kinv_mul_F]
    by_cases hd : (q : k) - (q : k)⁻¹ = 0
    · simp [hd, sq_eq_one hd]
    · match_scalars <;> field_simp <;> ring
  · have hFE : Commute (F q * E q) (K q) := by
      change F q * E q * K q = K q * (F q * E q)
      rw [← mul_assoc (K q), hKF, smul_mul_assoc, mul_assoc (F q) (K q), K_mul_E, mul_smul_comm,
        smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 h0), one_smul, mul_assoc]
    have hK : Commute (Kinv q) (K q) := (Kinv_mul_K q).trans (K_mul_Kinv q).symm
    exact (hFE.smul_left _).add_left (((Commute.refl _).smul_left _).add_left (hK.smul_left _))

/-- The Casimir element with `E F` in place of `F E`. -/
theorem casimir_eq : casimir q = ((q : k) - (q : k)⁻¹) ^ 2 • (E q * F q) +
    ((q : k)⁻¹ • K q + (q : k) • Kinv q) := by
  have h : E q * F q = F q * E q + ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
    rw [← E_mul_F_sub_F_mul_E]
    abel
  rw [casimir, h]
  by_cases hd : (q : k) - (q : k)⁻¹ = 0
  · simp [← sub_eq_zero.1 hd]
  · match_scalars <;> field_simp <;> ring

/-- On a highest weight vector of weight `l` the Casimir element acts as `q l + q⁻¹ l⁻¹`. -/
theorem casimir_highestWeight {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : QuantumSlTwo q →ₐ[k] Module.End k V) {v : V} {l : kˣ} (hE : ρ (E q) v = 0)
    (hK : ρ (K q) v = (l : k) • v) :
    ρ (casimir q) v = ((q : k) * l + (q : k)⁻¹ * (l : k)⁻¹) • v := by
  have hKi : ρ (Kinv q) v = (l : k)⁻¹ • v := by
    have h : ρ (Kinv q) (ρ (K q) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply]
    rw [hK, map_smul] at h
    rw [← h, smul_smul, inv_mul_cancel₀ l.ne_zero, one_smul, h]
  simp [casimir, hE, hK, hKi, add_smul, smul_smul]

/-- On the standard representation the Casimir element is the scalar `q² + q⁻²`. -/
theorem standardRep_casimir {q : kˣ} (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    standardRep h₁ h₂ (casimir q) = Matrix.scalar (Fin 2) ((q : k) ^ 2 + ((q : k) ^ 2)⁻¹) := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [casimir]
  · field_simp
  · field_simp
    ring

/-- The counit of the Casimir element is `q + q⁻¹`. -/
theorem counit_casimir : Coalgebra.counit (R := k) (casimir q) = (q : k) + (q : k)⁻¹ := by
  simp [casimir]

/-- The Casimir element is not a scalar, unless `q³ = 1`. -/
theorem casimir_ne_algebraMap {q : kˣ} (h₂ : q ≠ -1) (h₃ : (q : k) ^ 3 ≠ 1) (c : k) :
    casimir q ≠ algebraMap k (QuantumSlTwo q) c := by
  have h₁ : q ≠ 1 := by
    rintro rfl
    simp at h₃
  intro h
  have ha := counit_casimir q
  have hb := congrFun (congrFun (standardRep_casimir h₁ h₂) 0) 0
  rw [h] at ha hb
  simp [Matrix.algebraMap_matrix_apply] at ha hb
  have h0 : (q : k) ≠ 0 := q.ne_zero
  have h4 : ((q : k) ^ 3 - 1) * ((q : k) - 1) = 0 := by
    have := ha.symm.trans hb
    field_simp at this
    linear_combination -this
  rcases mul_eq_zero.1 h4 with h | h
  exacts [h₃ (sub_eq_zero.1 h), h₁ (Units.ext (sub_eq_zero.1 h))]

/-- The projection onto the small quantum group, the homomorphism with `E ↦ E`, `F ↦ F` and `K ↦ K`,
maps the Casimir element to `ζ - ζ⁻¹` times the Casimir element there. -/
theorem map_casimir (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)] (hℓ : 1 < ℓ)
    (π : QuantumSlTwo ζ →ₐ[k] SmallSlTwo ζ ℓ) (hE : π (E ζ) = SmallSlTwo.E ζ ℓ)
    (hF : π (F ζ) = SmallSlTwo.F ζ ℓ) (hK : π (K ζ) = SmallSlTwo.K ζ ℓ) :
    π (casimir ζ) = ((ζ : k) - (ζ : k)⁻¹) • SmallSlTwo.casimir ζ ℓ := by
  have hd := SmallSlTwo.sub_inv_ne_zero ζ ℓ hℓ
  have hKi : π (Kinv ζ) = SmallSlTwo.K ζ ℓ ^ (ℓ - 1) := left_inv_eq_right_inv
    (by rw [← hK, ← map_mul, Kinv_mul_K, map_one]) (SmallSlTwo.K_mul_K_pow ζ ℓ)
  simp [casimir, SmallSlTwo.casimir, hE, hF, hK, hKi, smul_smul, hd, sq]

end Published2.QuantumCasimir.Sanity
