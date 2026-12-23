/-
The two-dimensional evaluation module of the quantum affine algebra of 𝔰𝔩₂.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The two-dimensional evaluation module

The quantum affine algebra of `𝔰𝔩₂` acts on the two-dimensional module of `U_q(𝔰𝔩₂)` through Jimbo's
evaluation homomorphism, for every value `a ≠ 0` of the spectral parameter.

## Main definitions

* `Published3.QuantumAffine.evaluationRep C q a hq`: the two-dimensional evaluation module, as an
  algebra homomorphism to the complex `2 × 2` matrices.
-/

noncomputable section

namespace Published3.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine

/-- The matrices of Drinfeld's generators of the quantum affine algebra of `𝔰𝔩₂` on the evaluation
module `V(1)_a`, in the basis `v₀`, `v₁`:

* `x^+_{1,r}` sends `v₁` to `a^(-r) v₀` and `v₀` to `0`;
* `x^-_{1,r}` sends `v₀` to `a^(-r) v₁` and `v₁` to `0`;
* `h_{1,r}` has the eigenvalue `a^(-r) q^(-r) [r]_q / r` on `v₀` and `-a^(-r) q^r [r]_q / r` on
  `v₁`;
* `k_1^{±1}` has the eigenvalue `q^{±1}` on `v₀` and `q^{∓1}` on `v₁`;
* `c^{±1/2}` acts as the identity. -/
def evaluationGen (q a : ℂˣ) : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .inl (s, _, r) => ((a ^ (-r) : ℂˣ) : ℂ) • if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]
  | .inr (.inl (_, r)) => (((a ^ (-r.1) : ℂˣ) : ℂ) * qInt q r.1 / (r.1 : ℂ)) •
      .diagonal ![((q ^ (-r.1) : ℂˣ) : ℂ), -((q ^ r.1 : ℂˣ) : ℂ)]
  | .inr (.inr (.inl (s, _))) =>
      .diagonal ![((q ^ (s : ℤ) : ℂˣ) : ℂ), ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ)]
  | .inr (.inr (.inr _)) => 1

section Relations

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)

private theorem lift_freeC (s : ℤˣ) : FreeAlgebra.lift ℂ (evaluationGen q a) (freeC s) = 1 := by
  simp [freeC, evaluationGen]

private theorem lift_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (evaluationGen q a) (freeCPow n) = 1 := by
  unfold freeCPow
  split_ifs <;> simp [lift_freeC]

private theorem lift_freeX (s : ℤˣ) (i : Fin 1) (r : ℤ) :
    FreeAlgebra.lift ℂ (evaluationGen q a) (freeX s i r) =
      ((a ^ (-r) : ℂˣ) : ℂ) • if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] := by
  simp [freeX, evaluationGen]

private theorem lift_freeH (i : Fin 1) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ (evaluationGen q a) (freeH i r) =
      (((a ^ (-r.1) : ℂˣ) : ℂ) * qInt q r.1 / (r.1 : ℂ)) •
        .diagonal ![((q ^ (-r.1) : ℂˣ) : ℂ), -((q ^ r.1 : ℂˣ) : ℂ)] := by
  simp [freeH, evaluationGen]

private theorem lift_freeK (s : ℤˣ) (i : Fin 1) :
    FreeAlgebra.lift ℂ (evaluationGen q a) (freeK s i) =
      .diagonal ![((q ^ (s : ℤ) : ℂˣ) : ℂ), ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ)] := by
  simp [freeK, evaluationGen]

private theorem expCoeff_diagonal (e : ℕ → Fin 2 → ℂ) (n : ℕ) :
    expCoeff (fun m => Matrix.diagonal (e m)) n =
      Matrix.diagonal fun i => expCoeff (fun m => e m i) n := by
  have h := map_expCoeff (Matrix.diagonalAlgHom ℂ (n := Fin 2) (α := ℂ)) e n
  simp only [Matrix.diagonalAlgHom_apply] at h
  rw [← h]
  congr 1
  funext i
  exact map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) i) e n

/-- The image of an exponent in the series `φ^s`. -/
private theorem lift_exponent {v : ℂˣ} (s : ℤˣ) (k : ℕ) :
    FreeAlgebra.lift ℂ (evaluationGen v a) (if hk : k = 0 then 0
        else (((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ))) •
          freeH 0 ⟨(s : ℤ) * k, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hk)⟩) =
      Matrix.diagonal ![((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) *
          (1 - ((v ^ (-(2 * (s : ℤ) * k)) : ℂˣ) : ℂ)) / k,
        ((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) *
          (1 - ((v ^ (2 * (s : ℤ) * k) : ℂˣ) : ℂ)) / k] := by
  rcases eq_or_ne k 0 with rfl | hk
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hs : ((s : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 s.ne_zero
  have e1 := val_zpow_mul_val_zpow v (a := -((s : ℤ) * k)) (b := -((s : ℤ) * k))
    (c := -(2 * (s : ℤ) * k)) (by ring)
  have e2 := val_zpow_mul_val_zpow v (a := (s : ℤ) * k) (b := (s : ℤ) * k)
    (c := 2 * (s : ℤ) * k) (by ring)
  have e3 := val_zpow_mul_neg v ((s : ℤ) * k)
  have e4 : ((s : ℤ) : ℂ) * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) *
      (((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) * qInt v ((s : ℤ) * k) / (((s : ℤ) * k : ℤ) : ℂ)) =
      ((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) *
        (((v ^ ((s : ℤ) * k) : ℂˣ) : ℂ) - ((v ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ)) / k := by
    rw [← sub_inv_mul_qInt, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [dif_neg hk, map_smul, lift_freeH, ← e1, ← e2, smul_smul, e4, ← Matrix.diagonal_smul]
  simp only [Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty]
  refine congrArg Matrix.diagonal (congrArg₂ (fun x y => ![x, y]) ?_ ?_) <;>
    linear_combination (((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) / k) * e3

private theorem lift_freePhi (s : ℤˣ) (n : ℤ) :
    FreeAlgebra.lift ℂ (evaluationGen (qPow C q 0) a) (freePhi C q s 0 n) =
      if n = 0 then .diagonal ![((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ),
        ((qPow C q 0 ^ (-(s : ℤ)) : ℂˣ) : ℂ)]
      else if 0 ≤ (s : ℤ) * n then
        (((a ^ (-n) : ℂˣ) : ℂ) * (((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ) -
          ((qPow C q 0 ^ (-(s : ℤ)) : ℂˣ) : ℂ))) • .diagonal ![1, -1]
      else 0 := by
  by_cases h1 : 0 ≤ (s : ℤ) * n
  swap
  · have h2 : n ≠ 0 := by rintro rfl; simp at h1
    rw [freePhi, if_neg h1, map_zero, if_neg h2, if_neg h1]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h1
  have hn : n = (s : ℤ) * m := by
    rw [← hm, ← mul_assoc]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hnm : n = 0 ↔ m = 0 := by simp [hn]
  rw [freePhi, if_pos h1, hm, Int.toNat_natCast, map_mul, map_expCoeff, lift_freeK]
  generalize qPow C q 0 = v
  simp only [lift_exponent]
  rw [expCoeff_diagonal, Matrix.diagonal_mul_diagonal]
  have r0 : ∀ k : ℕ, ((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) = ((a ^ (-(s : ℤ)) : ℂˣ) : ℂ) ^ k := by
    intro k
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_mul]
  have r1 : ∀ (t : ℤ) (k : ℕ), ((v ^ (t * k) : ℂˣ) : ℂ) = ((v ^ t : ℂˣ) : ℂ) ^ k := by
    intro t k
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  have f0 := expCoeff_ratio (fun k => ((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) *
    (1 - ((v ^ (-(2 * (s : ℤ) * k)) : ℂˣ) : ℂ)) / k) ((a ^ (-(s : ℤ)) : ℂˣ) : ℂ)
    ((v ^ (-(2 * (s : ℤ))) : ℂˣ) : ℂ) (fun k hk => by
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk), r0, ← neg_mul, r1]) m
  have f1 := expCoeff_ratio (fun k => ((a ^ (-((s : ℤ) * k)) : ℂˣ) : ℂ) *
    (1 - ((v ^ (2 * (s : ℤ) * k) : ℂˣ) : ℂ)) / k) ((a ^ (-(s : ℤ)) : ℂˣ) : ℂ)
    ((v ^ (2 * (s : ℤ)) : ℂˣ) : ℂ) (fun k hk => by
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk), r0, r1]) m
  rw [← r0, ← hn, ← val_zpow_mul_val_zpow v (a := -(s : ℤ)) (b := -(s : ℤ)) (by ring)] at f0
  rw [← r0, ← hn, ← val_zpow_mul_val_zpow v (a := (s : ℤ)) (b := (s : ℤ)) (by ring)] at f1
  have e3 := val_zpow_mul_neg v (s : ℤ)
  by_cases h2 : n = 0
  · rw [if_pos h2]
    rw [if_pos (hnm.1 h2)] at f0 f1
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    fin_cases j
    · exact (congrArg _ f0).trans (mul_one _)
    · exact (congrArg _ f1).trans (mul_one _)
  · rw [if_neg h2, if_pos (Int.natCast_nonneg m), ← Matrix.diagonal_smul]
    rw [if_neg fun h => h2 (hnm.2 h)] at f0 f1
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    fin_cases j
    · refine (congrArg _ f0).trans ?_
      change ((v ^ (s : ℤ) : ℂˣ) : ℂ) * _ = _ * 1
      linear_combination (-((a ^ (-n) : ℂˣ) : ℂ) * ((v ^ (-(s : ℤ)) : ℂˣ) : ℂ)) * e3
    · refine (congrArg _ f1).trans ?_
      change ((v ^ (-(s : ℤ)) : ℂˣ) : ℂ) * _ = _ * (-1)
      linear_combination (-((a ^ (-n) : ℂˣ) : ℂ) * ((v ^ (s : ℤ) : ℂˣ) : ℂ)) * e3

private theorem diagonal_mul_root (s : ℤˣ) (x y : ℂ) :
    Matrix.diagonal ![x, y] * (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) =
      (if s = 1 then x else y) • if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] := by
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private theorem root_mul_diagonal (s : ℤˣ) (x y : ℂ) :
    (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) * Matrix.diagonal ![x, y] =
      (if s = 1 then y else x) • if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] := by
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private theorem root_mul_root (s : ℤˣ) :
    ((if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) : Matrix (Fin 2) (Fin 2) ℂ) *
      (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) = 0 := by
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private theorem lift_eq_of_rel (hq : qPow C q 0 ^ 2 ≠ 1) (u w : FreeAlgebra ℂ (Gen (Fin 1)))
    (h : Rel C q u w) : FreeAlgebra.lift ℂ (evaluationGen (qPow C q 0) a) u =
      FreeAlgebra.lift ℂ (evaluationGen (qPow C q 0) a) w := by
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  have hc : C.cartan 0 0 = 2 := C.cartan_diag 0
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [lift_freeC]
  · simp [lift_freeC]
  · rw [map_mul, lift_freeK, lift_freeK, map_one, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun k => ?_)
    fin_cases k
    · exact val_zpow_mul_neg _ s
    · exact val_zpow_mul_neg _ (-s)
  · rw [Subsingleton.elim j i]
  · rw [map_mul, map_mul, lift_freeK, lift_freeH, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hc, map_mul, map_smul, map_mul, lift_freeK,
      lift_freeX, mul_smul_comm, smul_mul_assoc, diagonal_mul_root, root_mul_diagonal]
    simp only [smul_smul]
    refine congrArg (· • _) ?_
    have h1 := val_zpow_mul_val_zpow (qPow C q 0) (a := 2) (b := -1) (c := 1) (by norm_num)
    have h2 := val_zpow_mul_val_zpow (qPow C q 0) (a := -2) (b := 1) (c := -1) (by norm_num)
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [if_true, Units.val_one, one_mul]
      linear_combination (-((a ^ (-r) : ℂˣ) : ℂ)) * h1
    · simp only [if_neg hneg, Units.val_one, Units.val_neg, neg_mul, one_mul]
      linear_combination (-((a ^ (-r) : ℂˣ) : ℂ)) * h2
  · rw [map_sub, map_mul, map_mul, lift_freeH, lift_freeH, smul_mul_smul_comm, smul_mul_smul_comm,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm, sub_self]
    split_ifs
    · rw [map_smul, map_sub, lift_freeCPow, lift_freeCPow, sub_self, smul_zero]
    · rw [map_zero]
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hc, map_sub, map_mul, map_mul, map_smul,
      map_mul, lift_freeX, lift_freeCPow, lift_freeH, lift_freeX, one_mul, smul_mul_smul_comm,
      smul_mul_smul_comm, diagonal_mul_root, root_mul_diagonal]
    generalize qPow C q 0 = v
    simp only [smul_smul, ← sub_smul]
    refine congrArg (· • _) ?_
    rw [mul_two, qInt_add,
      ← val_zpow_mul_val_zpow a (a := -r.1) (b := -l) (c := -(r.1 + l)) (by ring)]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [if_true, Units.val_one, Int.cast_one]
      ring
    · simp only [if_neg hneg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
  · simp only [map_sub, map_smul, map_mul, lift_freeX, smul_mul_smul_comm, root_mul_root,
      smul_zero, sub_zero]
  · have hv : (qPow C q 0 : ℂ) - (((qPow C q 0)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
      intro h
      refine hq (Units.ext ?_)
      rw [pow_two, Units.val_mul, Units.val_one]
      nth_rewrite 2 [sub_eq_zero.1 h]
      exact Units.mul_inv _
    have h5 : FreeAlgebra.lift ℂ (evaluationGen (qPow C q 0) a) (freePhi C q 1 0 (r + l)) -
        FreeAlgebra.lift ℂ (evaluationGen (qPow C q 0) a) (freePhi C q (-1) 0 (r + l)) =
        (((a ^ (-(r + l)) : ℂˣ) : ℂ) * ((qPow C q 0 : ℂ) - (((qPow C q 0)⁻¹ : ℂˣ) : ℂ))) •
          .diagonal ![1, -1] := by
      generalize r + l = n
      rw [lift_freePhi, lift_freePhi]
      simp only [Units.val_one, Units.val_neg, one_mul, neg_mul, neg_neg, zpow_one, zpow_neg_one]
      rcases lt_trichotomy n 0 with h | rfl | h
      · rw [if_neg h.ne, if_neg h.ne, if_neg (by omega), if_pos (by omega), zero_sub, ← neg_smul]
        congr 1
        ring
      · rw [if_pos rfl, if_pos rfl]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · rw [if_neg h.ne', if_neg h.ne', if_pos (by omega), if_neg (by omega), sub_zero]
    rw [Subsingleton.elim i 0, map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
      lift_freeCPow, lift_freeCPow, one_mul, one_mul, h5, smul_smul, lift_freeX, lift_freeX,
      if_pos rfl, if_neg hneg, smul_mul_smul_comm, smul_mul_smul_comm, mul_left_comm,
      inv_mul_cancel₀ hv, mul_one, mul_comm ((a ^ (-l) : ℂˣ) : ℂ), ← smul_sub,
      val_zpow_mul_val_zpow a (a := -r) (b := -l) (c := -(r + l)) (by ring)]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

end Relations

/-- The **two-dimensional evaluation module** `V(1)_a` of the quantum affine algebra of `𝔰𝔩₂`, as an
algebra homomorphism to the `2 × 2` matrices: the two-dimensional module of `U_q(𝔰𝔩₂)`, on which the
quantum affine algebra acts through the evaluation homomorphism `ev_a`. On the basis `v₀`, `v₁` with
`k_1 v₀ = q v₀`, `k_1 v₁ = q⁻¹ v₁`, `x_1^+ v₁ = v₀` and `x_1^- v₀ = v₁` the generator `x^+_{1,r}`
acts as `q^(-r) a^(-r) k_1^r x_1^+`, the generator `x^-_{1,r}` as `q^(-r) a^(-r) x_1^- k_1^r`, and
`c^{1/2}` as the identity.

See more: chari-a-n-pressley-quantum-affine-algebras p.11
Convention: `C` is the Cartan matrix `(2)` of `𝔰𝔩₂` with any symmetrizer `d`, and the `q` of the source is `q_1 = q ^ d`; the source has `d = 1`. Instead of `q` not a root of unity only `q_1 ^ 2 ≠ 1` is asked. -/
def evaluationRep (C : CartanDatum (Fin 1)) (q a : ℂˣ) (hq : qPow C q 0 ^ 2 ≠ 1) :
    QuantumAffine C q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumAffine.lift (evaluationGen (qPow C q 0) a) (lift_eq_of_rel C q a hq)

end Published3.QuantumAffine
