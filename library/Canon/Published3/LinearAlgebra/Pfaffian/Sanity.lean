import Canon.Lemmas.Checks.CharacterVariety.TwoFormPower
import Canon.Published3.LinearAlgebra.Pfaffian

/-!
# Tests for the Pfaffian

The Pfaffians of the matrices of size 2 and 4, the behaviour under a change of basis, and the
square, which is the determinant. -/

namespace Published3.Pfaffian.Sanity

open Equiv Matrix

variable {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ}

/-- Without the factor in front, the formula is the pair sum of the lemmas. -/
private theorem mul_pfaffian (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    (2 ^ N * N.factorial : ℕ) * pfaffian A = pairSum A := by
  have h : (2 ^ N * N.factorial : ℚ) ≠ 0 := by positivity
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, pfaffian, pairSum]
  push_cast
  rw [smul_inv_smul₀ h]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact congrArg _ (Fintype.prod_equiv (finCongr (by omega)) _ _ fun i => rfl)

/-- A Pfaffian is known when the sum over the permutations is. -/
private theorem eq_of_pairSum {A : Matrix (Fin (2 * N)) (Fin (2 * N)) R} {x : R}
    (h : pairSum A = (2 ^ N * N.factorial : ℕ) * x) : pfaffian A = x := by
  rw [← mul_pfaffian, ← nsmul_eq_mul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective R (by positivity) h

/-- Value. The empty matrix has the Pfaffian 1. -/
theorem zero (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : pfaffian A = 1 := by
  simp [pfaffian]

/-- Value. The Pfaffian of a skew-symmetric matrix of size 2 is its upper right entry. -/
theorem two (a : R) : pfaffian (N := 1) !![0, a; -a, 0] = a := by
  refine eq_of_pairSum ?_
  have h : (Finset.univ : Finset (Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [pairSum, h, Finset.sum_pair (by decide)]
  simp
  ring

/-- Value. The Pfaffian of a skew-symmetric matrix of size 4. -/
theorem four (a b c d e f : R) :
    pfaffian (N := 2) !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
      = a * f - b * e + c * d := by
  refine eq_of_pairSum ?_
  have h (τ : Perm (Fin (2 * 2))) (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) :
      ∏ k : Fin (2 * 2 / 2), A (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩)
        = A (τ 0) (τ 1) * A (τ 2) (τ 3) :=
    Fin.prod_univ_two _
  have h1 (f : Perm (Fin (2 * 2)) → R) : ∑ σ, f σ = ∑ p : Fin 4, ∑ q : Fin 3,
      ∑ r : Fin 2, f (Perm.decomposeFin.symm (p, Perm.decomposeFin.symm (q,
        Perm.decomposeFin.symm (r, 1)))) := by
    simp only [← (Perm.decomposeFin (n := 3)).symm.sum_comp,
      ← (Perm.decomposeFin (n := 2)).symm.sum_comp, ← (Perm.decomposeFin (n := 1)).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_subsingleton _ (1 : Perm (Fin 1))]
  have h2 (p : Fin 4) (σ : Perm (Fin 3)) : Perm.decomposeFin.symm (p, σ) 2 = swap 0 p (σ 1).succ :=
    Perm.decomposeFin_symm_apply_succ σ p 1
  have h3 (p : Fin 4) (σ : Perm (Fin 3)) : Perm.decomposeFin.symm (p, σ) 3 = swap 0 p (σ 2).succ :=
    Perm.decomposeFin_symm_apply_succ σ p 2
  have h4 (p : Fin 3) (σ : Perm (Fin 2)) : Perm.decomposeFin.symm (p, σ) 2 = swap 0 p (σ 1).succ :=
    Perm.decomposeFin_symm_apply_succ σ p 1
  simp only [pairSum, h, h1]
  simp [Fin.sum_univ_succ, Perm.decomposeFin.symm_sign, h2, h3, h4, swap_apply_def,
    show (2 : Fin 3).succ = 3 from rfl]
  ring

/-- Property. The Pfaffian of `W A Wᵀ` is that of `A` times the determinant of `W`. -/
theorem congruence (A W : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    pfaffian (W * A * Wᵀ) = pfaffian A * W.det := by
  have h := pairSum_transpose_mul_mul (even_two_mul N) A Wᵀ
  rw [transpose_transpose, det_transpose] at h
  refine eq_of_pairSum (h.trans ?_)
  rw [← mul_pfaffian]
  ring

/-- Property. The square of the Pfaffian of a real skew-symmetric matrix is the determinant. -/
theorem sq {A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hA : Aᵀ = -A) :
    pfaffian A ^ 2 = A.det := by
  have h := Checks.TwoFormPower.pairSum_sq hA
  rw [← mul_pfaffian, mul_pow] at h
  push_cast at h
  exact mul_left_cancel₀ (by positivity) h

/-- Property. For every matrix `A` the formula gives the Pfaffian of the skew-symmetric matrix
`(A - Aᵀ) / 2`. -/
theorem skew (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    pfaffian A = pfaffian ((2⁻¹ : ℚ) • (A - Aᵀ)) := by
  -- the formula with different matrices for the pairs
  let F (B : Fin N → Matrix (Fin (2 * N)) (Fin (2 * N)) R) : R := ∑ τ : Perm (Fin (2 * N)),
    Perm.sign τ • ∏ k : Fin N, B k (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩)
  have hp (B) (k : Fin N) (C : Matrix (Fin (2 * N)) (Fin (2 * N)) R) (τ : Perm (Fin (2 * N))) :
      ∏ j : Fin N, Function.update B k C j (τ ⟨2 * j, by omega⟩) (τ ⟨2 * j + 1, by omega⟩)
        = C (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩) * ∏ j ∈ Finset.univ.erase k,
          B j (τ ⟨2 * j, by omega⟩) (τ ⟨2 * j + 1, by omega⟩) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hF (B) (k : Fin N) (C : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
      F (Function.update B k Cᵀ) = -F (Function.update B k C) := by
    simp only [F, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩)) _ _
      fun τ => ?_
    rw [hp, hp, Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_swap (by simp [Fin.ext_iff])]
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, transpose_apply]
    rw [mul_neg_one, Units.neg_smul, neg_neg]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : (j : ℕ) ≠ k := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    rw [swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
  have key (s : Finset (Fin N)) :
      F (fun k => if k ∈ s then (2⁻¹ : ℚ) • (A - Aᵀ) else A) = F fun _ => A := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      set B := fun k => if k ∈ s then (2⁻¹ : ℚ) • (A - Aᵀ) else A with hB
      have h1 : (fun j => if j ∈ insert k s then (2⁻¹ : ℚ) • (A - Aᵀ) else A)
          = Function.update B k ((2⁻¹ : ℚ) • (A - Aᵀ)) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, hB]
      have h2 : Function.update B k A = B := by
        rw [Function.update_eq_self_iff]
        simp [hB, hk]
      have h3 : F (Function.update B k ((2⁻¹ : ℚ) • (A - Aᵀ)))
          = (2⁻¹ : ℚ) • (F (Function.update B k A) - F (Function.update B k Aᵀ)) := by
        simp only [F, hp, ← Finset.sum_sub_distrib, Finset.smul_sum, ← smul_sub, ← sub_mul]
        exact Finset.sum_congr rfl fun τ _ =>
          (congrArg (Perm.sign τ • ·) (smul_mul_assoc (2⁻¹ : ℚ) _ _)).trans (smul_comm _ _ _)
      rw [h1, h3, hF, h2, ih, sub_neg_eq_add, ← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have h := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  exact congrArg ((2 ^ N * N.factorial : ℚ)⁻¹ • ·) h.symm

end Published3.Pfaffian.Sanity
