/-
The inverse of the R-matrix of the small quotient of U_q(sl₂), and its universality.
-/
import Canon.Lemmas.Hopf.RMatrix
import Canon.Models.QuantumSl2.SmallHexagon

/-!
# The inverse of the R-matrix of `u_q(sl₂)`

The R-matrix `R = R_K Θ` of `UqSl2.SmallU q ℓ` is a universal R-matrix in the sense of
`Hopf.IsUniversalRMatrix`, and its inverse is `Θ⁻¹ R_K⁻¹` with
`Θ⁻¹ = ∑ (-1)^n q^(-n(n-1)) c_n E^n ⊗ F^n` and `R_K⁻¹ = (1/ℓ) ∑ q^(2ij) K^i ⊗ K^j`.

## Main results

* `UqSl2.isUniversalRMatrix_rMatrix`: the universality.
* `UqSl2.thetaInv_mul_cartanInv_mul_rMatrix`: the inverse.
-/

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

variable (q ℓ) in
/-- The R-matrix of the small quotient of `U_q(sl₂)` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix : Hopf.IsUniversalRMatrix k (A := SmallU q ℓ) (rMatrix q ℓ) where
  isUnit := rMatrix_isUnit
  mul_comul x := (rMatrix_comul_op x).symm
  comul_fst := by
    rw [← Hopf.comulFst_apply]
    exact rMatrix_comul_left
  comul_snd := by
    rw [← Hopf.comulSnd_apply]
    exact rMatrix_comul_right

omit [IsSmallRoot q ℓ] in
/-- The alternating sum `∑ᵢ (-1)^i p^(i choose 2) [n choose i]_p` is `0` for `n ≥ 1`. -/
theorem sum_neg_one_pow_mul_qBinom (p : k) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Finset.range (n + 1), (-1) ^ i * p ^ i.choose 2 * Gaussian.qBinom p n i = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  set g : ℕ → k := fun i => (-1) ^ i * p ^ (i + i.choose 2) * Gaussian.qBinom p n i with hg
  have hstep : ∀ i, (-1 : k) ^ (i + 1) * p ^ (i + 1).choose 2 *
      Gaussian.qBinom p (n + 1) (i + 1) = g (i + 1) - g i := fun i => by
    simp only [hg, Gaussian.qBinom_succ_succ,
      show (i + 1).choose 2 = i + i.choose 2 by rw [Nat.choose_succ_succ']; simp]
    ring
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_range_sub g]
  simp [hg, Gaussian.qBinom_eq_zero_of_lt p (Nat.lt_succ_self n)]

/-- `(∑ (-1)^n q^(-n(n-1)) c_n X^n) (∑ c_m X^m) = 1` for `X = E ⊗ F`. -/
theorem thetaInv_mul_thetaR :
    (∑ n ∈ Finset.range ℓ, ((-1) ^ n * qm q ^ n.choose 2 * rCoeff q n) •
        ((toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ n))) * thetaR q ℓ = 1 := by
  set X : SmallU q ℓ ⊗[k] SmallU q ℓ := toSmall q ℓ (gen .E) ⊗ₜ[k] toSmall q ℓ (gen .F) with hX
  have hpow : ∀ n, (toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ n) = X ^ n :=
    fun n => by rw [hX, Algebra.TensorProduct.tmul_pow]
  have hXl : X ^ ℓ = 0 := by
    rw [hX, Algebra.TensorProduct.tmul_pow, SmallR.E_pow_ell, zero_tmul]
  set g : ℕ → ℕ → SmallU q ℓ ⊗[k] SmallU q ℓ := fun n m =>
    ((-1) ^ n * qm q ^ n.choose 2 * rCoeff q n * rCoeff q m) • X ^ (n + m) with hg
  have hg0 : ∀ n m, ℓ ≤ n + m → g n m = 0 := fun n m h => by
    simp only [hg]
    rw [show n + m = ℓ + (n + m - ℓ) by omega, pow_add, hXl, zero_mul, smul_zero]
  rw [thetaR, Finset.sum_mul_sum]
  calc ∑ n ∈ Finset.range ℓ, ∑ m ∈ Finset.range ℓ,
        (((-1) ^ n * qm q ^ n.choose 2 * rCoeff q n) •
            ((toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ n))) *
          (rCoeff q m • ((toSmall q ℓ (gen .E) ^ m) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ m)))
      = ∑ n ∈ Finset.range ℓ, ∑ m ∈ Finset.range (ℓ - n), g n m := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [SmallDrinfeld.sum_range_sub g ℓ n (hg0 n)]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [hg]
        rw [hpow, hpow, smul_mul_smul_comm, ← pow_add]
    _ = ∑ N ∈ Finset.range ℓ, ∑ i ∈ Finset.range (N + 1), g i (N - i) :=
        (SmallDrinfeld.sum_triangle g ℓ).symm
    _ = ∑ N ∈ Finset.range ℓ, if N = 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun N hN => ?_
        have hN' := Finset.mem_range.mp hN
        have hterm : ∀ i ∈ Finset.range (N + 1), g i (N - i) =
            ((-1) ^ i * qm q ^ i.choose 2 * Gaussian.qBinom (qm q) N i * rCoeff q N) • X ^ N := by
          intro i hi
          have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [hg]
          rw [Nat.add_sub_cancel' hi', mul_assoc _ (rCoeff q i),
            ← SmallDrinfeld.rCoeff_mul_qBinom hN' hi']
          congr 1
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul]
        split_ifs with h0
        · subst h0; simp [SmallR.rCoeff_zero]
        · rw [sum_neg_one_pow_mul_qBinom _ h0, zero_mul, zero_smul]
    _ = 1 := by
        rw [Finset.sum_ite_eq' (Finset.range ℓ) 0 fun _ => (1 : SmallU q ℓ ⊗[k] SmallU q ℓ),
          if_pos (Finset.mem_range.mpr (IsSmallRoot.pos q))]

/-- The multiplication by `ℓ - 1` is an involution of the residues modulo `ℓ`. -/
theorem pred_mul_mod_involutive {j : ℕ} (hj : j < ℓ) :
    (ℓ - 1) * ((ℓ - 1) * j % ℓ) % ℓ = j := by
  rw [Nat.mul_mod_mod, ← mul_assoc]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases m with _ | m
  · simp at hj; simp [hj]
  · rw [show (m + 1) * (m + 1) * j = j + (m + 1 + 1) * (m * j) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- `R_K⁻¹ = (1/ℓ) ∑ q^(2ij) K^i ⊗ K^j`. -/
theorem cartanInv_eq_sum :
    cartanRInv q ℓ = (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
      qp q ^ (i * j) • ((toSmall q ℓ (gen .K) ^ i) ⊗ₜ[k] (toSmall q ℓ (gen .K) ^ j)) := by
  set K₀ := toSmall q ℓ (gen .K) with hk
  have hKi : toSmall q ℓ (gen .Kinv) = K₀ ^ (ℓ - 1) := by
    refine left_inv_eq_right_inv (SmallR.Kinv_mul_K') ?_
    rw [← pow_succ', Nat.sub_add_cancel (IsSmallRoot.pos q), SmallR.K_pow_ell]
  have hqm : qm q = qp q ^ (ℓ - 1) := by
    refine left_inv_eq_right_inv (SmallR.qm_mul_qp) ?_
    rw [← pow_succ', Nat.sub_add_cancel (IsSmallRoot.pos q), (SmallR.qp_isPrimitiveRoot (q := q) (ℓ := ℓ)).pow_eq_one]
  rw [cartanRInv, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_nbij' (fun j => (ℓ - 1) * j % ℓ) (fun j => (ℓ - 1) * j % ℓ) ?_ ?_ ?_ ?_ ?_
  · exact fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ (IsSmallRoot.pos q))
  · exact fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ (IsSmallRoot.pos q))
  · exact fun j hj => pred_mul_mod_involutive (Finset.mem_range.mp hj)
  · exact fun j hj => pred_mul_mod_involutive (Finset.mem_range.mp hj)
  · intro j hj
    have hK : toSmall q ℓ (gen .Kinv) ^ j = K₀ ^ ((ℓ - 1) * j % ℓ) := by
      rw [hKi, ← pow_mul, ← pow_eq_pow_mod _ SmallR.K_pow_ell]
    rw [hK, kProj, ← smul_tmul', sum_tmul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_tmul', hk, hqm, ← pow_mul,
      pow_eq_pow_mod ((ℓ - 1) * (i * j)) (SmallR.qp_isPrimitiveRoot (q := q) (ℓ := ℓ)).pow_eq_one,
      pow_eq_pow_mod (i * ((ℓ - 1) * j % ℓ)) (SmallR.qp_isPrimitiveRoot (q := q) (ℓ := ℓ)).pow_eq_one,
      Nat.mul_mod_mod, mul_left_comm]

/-- The inverse of the R-matrix `R_K Θ` is `Θ⁻¹ R_K⁻¹`. -/
theorem thetaInv_mul_cartanInv_mul_rMatrix :
    ((∑ n ∈ Finset.range ℓ, ((-1) ^ n * qm q ^ n.choose 2 * rCoeff q n) •
        ((toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ n))) * cartanRInv q ℓ) *
      rMatrix q ℓ = 1 := by
  rw [rMatrix, mul_assoc, ← mul_assoc (cartanRInv q ℓ), SmallR.cartanRInv_mul_cartanR, one_mul,
    thetaInv_mul_thetaR]

end UqSl2

end
