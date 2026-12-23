import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.SectorKernel
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The alternating pairing of weights of `SU(n)` at a level

`levelPairing r u v` is the sum over the permutations `σ` of `sign σ exp (-2πi ⟨u, v ∘ σ⟩ / r)`, the
entry of the S-matrix at `r` up to a factor. At the staircase it is the kernel of `(1, 0)` and a
power of `-i` times the Weyl denominator.

## Main definitions

* `Canon.levelPairing`

## Main results

* `Canon.levelPairing_staircase_eq_weylSine`, `Canon.levelPairing_staircase_ne_zero`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

/-- The alternating sum `∑ sign σ exp (-2πi ⟨u, v ∘ σ⟩ / r)` over the permutations `σ`. -/
def levelPairing (r : ℕ) (u v : Fin (m + 1) → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * expPiI (-(2 * tracelessForm u (v ∘ σ)) / r)

theorem levelPairing_comm (r : ℕ) (u v : Fin (m + 1) → ℤ) :
    levelPairing r u v = levelPairing r v u := by
  rw [levelPairing, levelPairing, ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv, ← tracelessForm_comp_perm σ u,
    tracelessForm_comm (u ∘ σ), show (v ∘ ⇑σ⁻¹) ∘ ⇑σ = v from funext fun i => by simp]

theorem levelPairing_comp_perm (r : ℕ) (π : Equiv.Perm (Fin (m + 1))) (u v : Fin (m + 1) → ℤ) :
    levelPairing r u (v ∘ π) = (π.sign : ℂ) * levelPairing r u v := by
  rw [levelPairing, levelPairing, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  rw [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul,
    Function.comp_assoc, ← mul_assoc]
  congr 1
  rcases Int.units_eq_one_or π.sign with e | e <;> simp [e]

theorem levelPairing_add_const (r : ℕ) (u v : Fin (m + 1) → ℤ) (c : ℤ) :
    levelPairing r (u + fun _ => c) v = levelPairing r u v :=
  sum_congr rfl fun σ _ => by rw [tracelessForm_add_left, tracelessForm_const, add_zero]

/-- The pairing is periodic in `r` times the vectors of sum zero. -/
theorem levelPairing_add_smul {r : ℕ} (hr : 0 < r) (u v : Fin (m + 1) → ℤ) {b : Fin (m + 1) → ℤ}
    (hb : ∑ i, b i = 0) : levelPairing r (u + (r : ℤ) • b) v = levelPairing r u v := by
  refine sum_congr rfl fun σ _ => congrArg _ (expPiI_eq_of_sub (-∑ i, v (σ i) * b i) ?_)
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [tracelessForm_add_left, tracelessForm_smul_left, tracelessForm_comm b,
    tracelessForm_of_sum_eq_zero _ hb]
  push_cast [Function.comp_apply]
  field_simp
  ring

/-- The conjugate is the pairing with the negative. -/
theorem conj_levelPairing (r : ℕ) (u v : Fin (m + 1) → ℤ) :
    (starRingEnd ℂ) (levelPairing r u v) = levelPairing r u (-v) := by
  rw [levelPairing, levelPairing, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, conj_expPiI, map_intCast, show (-v) ∘ ⇑σ = -(v ∘ ⇑σ) from rfl,
    tracelessForm_comm u (-(v ∘ ⇑σ)), tracelessForm_neg_left, tracelessForm_comm _ u]
  ring_nf

theorem levelPairing_staircase_eq_weilKernel (r : ℕ) (u : Fin (m + 1) → ℤ) :
    levelPairing r u (staircaseWeight (m + 1)) = weilKernel 1 0 0 r u := by
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ x : Fin m → Fin 1, (vectorOfSum 0 fun i => ((x i : ℕ) : ℤ)) = 0 := fun x => by
    funext i
    induction i using Fin.lastCases <;> simp [vectorOfSum]
  simp only [weilWave, h, smul_zero, add_zero, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, one_pow, one_smul, Nat.cast_one, Int.cast_zero, zero_mul, one_mul, zero_add,
    neg_div]

/-- The staircase reversed is a constant less it. -/
theorem neg_staircaseWeight (n : ℕ) : -staircaseWeight n =
    (staircaseWeight n ∘ Fin.revPerm) + fun _ => -((n : ℤ) - 1) := by
  funext i
  simp only [Pi.neg_apply, Pi.add_apply, Function.comp_apply, staircaseWeight, Fin.revPerm_apply,
    Fin.val_rev]
  omega

/-- Against the negative staircase the pairing changes by the sign of the reversal. -/
theorem levelPairing_neg_staircase (r : ℕ) (u : Fin (m + 1) → ℤ) :
    levelPairing r u (-staircaseWeight (m + 1)) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) *
        levelPairing r u (staircaseWeight (m + 1)) := by
  rw [neg_staircaseWeight, levelPairing_comm, levelPairing_add_const, levelPairing_comm,
    levelPairing_comp_perm]

/-- The alternant of the staircase is the product of the differences. -/
theorem alternant_staircaseWeight_eq_prod {a : ℕ} (x : Fin a → Circle) :
    alternant (staircaseWeight a) x =
      ∏ p ∈ univ.filter (fun p : Fin a × Fin a => p.1 < p.2), ((x p.1 : ℂ) - x p.2) := by
  have e : alternant (staircaseWeight a) x =
      (Matrix.vandermonde fun j => (x j.rev : ℂ)).det := by
    rw [← Matrix.det_transpose,
      ← Matrix.det_submatrix_equiv_self (Fin.revPerm : Equiv.Perm (Fin a)), alternant]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [← zpow_natCast]
    congr 1
    simp only [staircaseWeight, Fin.val_rev]
    omega
  rw [e, Matrix.det_vandermonde, prod_sigma']
  refine prod_nbij' (fun p => (p.2.rev, p.1.rev)) (fun p => ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa using hp
  · intro p hp
    simpa using hp
  · intro p _
    simp
  · intro p _
    simp
  · intro p _
    rfl

/-- At the staircase the pairing is a power of `-i` times the Weyl denominator. -/
theorem levelPairing_staircase_eq_weylSine (r : ℕ) (u : Fin (m + 1) → ℤ) :
    levelPairing r u (staircaseWeight (m + 1)) =
      (-Complex.I) ^ (univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2).card *
        weylSine ((r : ℝ)⁻¹ • fun k => (u k : ℝ)) := by
  set P := univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 with hP
  set t : Fin (m + 1) → ℝ := (r : ℝ)⁻¹ • fun k => (u k : ℝ) with ht
  have h1 : levelPairing r u (staircaseWeight (m + 1)) =
      Complex.exp ((Real.pi * (m : ℝ) * ∑ i, t i : ℝ) * Complex.I) *
        alternant (staircaseWeight (m + 1)) (expTorus (-t)) := by
    rw [alternant_expTorus, mul_sum, levelPairing]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_left_comm, expPiI_eq_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 4
    have hI : (tracelessForm u (staircaseWeight (m + 1) ∘ σ) : ℝ) =
        ∑ i, (u i : ℝ) * weylVector (m + 1) (σ i) := by
      rw [cast_tracelessForm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.sum_comp σ (staircaseWeight (m + 1))]
      rw [staircaseWeight_sub_mean]
    have hδ : ∀ i, (staircaseWeight (m + 1) i : ℝ) = weylVector (m + 1) i + (m : ℝ) / 2 :=
      fun i => by
        simp only [staircaseWeight, weylVector]
        push_cast
        ring
    simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hI,
      hδ, Pi.neg_apply, ht, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib, sum_div,
      ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hphase : Real.pi * (m : ℝ) * ∑ i, t i = ∑ p ∈ P, Real.pi * (t p.1 + t p.2) := by
    have hswap : ∑ p ∈ P, t p.2 =
        ∑ p ∈ univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.2 < p.1), t p.1 :=
      sum_nbij' Prod.swap Prod.swap (by simp [hP]) (by simp [hP]) (by simp) (by simp) (by simp)
    rw [← mul_sum, sum_add_distrib, hswap, hP,
      ← sum_union (disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2), ← filter_or, sum_filter,
      Fintype.sum_prod_type, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← sum_filter, sum_const, show univ.filter (fun b => a < b ∨ b < a) = univ.erase a by
      ext b
      simp [lt_or_lt_iff_ne, eq_comm], card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [h1, hphase, alternant_staircaseWeight_eq_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum,
    weylSine, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [expTorus, Circle.coe_exp, Pi.neg_apply, mul_sub, ← Complex.exp_add]
  push_cast
  rw [Complex.sin]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Off the walls the pairing at the staircase does not vanish. -/
theorem levelPairing_staircase_ne_zero {r : ℕ} (hr : 0 < r) {u : Fin (m + 1) → ℤ}
    (hu : ∀ i j, (r : ℤ) ∣ u i - u j → i = j) :
    levelPairing r u (staircaseWeight (m + 1)) ≠ 0 := by
  rw [levelPairing_staircase_eq_weylSine]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) ?_
  refine prod_ne_zero_iff.2 fun p hp => Complex.ofReal_ne_zero.2 ?_
  refine mul_ne_zero two_ne_zero fun h0 => ?_
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h0
  refine (mem_filter.1 hp).2.ne (hu _ _ ⟨z, ?_⟩)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  simp only [Pi.smul_apply, smul_eq_mul] at hz
  field_simp at hz
  exact_mod_cast (by linarith : (u p.1 : ℝ) - u p.2 = r * z)

end Canon

end
