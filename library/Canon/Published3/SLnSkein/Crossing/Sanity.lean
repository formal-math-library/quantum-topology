/-
Tests for the crossings, cups and caps of the vector representation of quantum sl_n.
-/
import Canon.Published3.SLnSkein.Crossing
import Canon.Lemmas.Links3.SLnVector.Laws
import Canon.QuantumGroup.JimboRMatrix
import Canon.QuantumGroup.QNumber

/-!
# Tests for the crossings, cups and caps of the vector representation of quantum `sl_n`
-/

namespace Published3.SLnVector.CrossingSanity

open Matrix
open scoped TensorProduct

variable {R : Type*} [CommRing R] (v : Rˣ) {n : ℕ}

/-- **The skein relation** `q^(1/n) X₊ - q^(-1/n) X₋ = (q - q⁻¹) ‖` for strands of the same
orientation. -/
theorem skein_relation (b : Bool) :
    ((v ^ 2 : Rˣ) : R) • (crossing v n b b).val -
        (((v ^ 2)⁻¹ : Rˣ) : R) • (crossing v n b b)⁻¹.val =
      (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) • 1 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, crossing_apply,
    crossing_inv_apply, crossingMatrix_self_apply, crossingMatrix_self_apply, one_apply]
  simp only [inv_pow, inv_inv, smul_eq_mul, Prod.mk.injEq]
  rw [Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- For strands of the same orientation it is `q^(-1/n)` times Jimbo's R-matrix, in the basis
numbered backwards. -/
theorem eq_jimboRMatrix (b : Bool) (i j : Fin n) :
    QuantumGroup.jimboRMatrix (v ^ (2 * n)) n (Pi.single i.rev 1 ⊗ₜ[R] Pi.single j.rev 1) =
      ((v ^ 2 : Rˣ) : R) • ∑ k, ∑ l, (crossing v n b b).val (k, l) (i, j) •
        (Pi.single k.rev (1 : R) ⊗ₜ[R] Pi.single l.rev (1 : R)) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n))
    i.rev j.rev
  simp only [Pi.basisFun_apply] at h
  rw [← h, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis]
  simp only [crossing_apply, crossingMatrix_self_apply, mul_smul, ← Finset.smul_sum]
  rw [smul_smul, Units.mul_inv, one_smul]
  simp only [add_smul, ite_and, ite_smul, zero_smul, one_smul, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, if_true,
    Pi.basisFun_apply, Fin.rev_inj, Fin.rev_lt_rev]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- At `q^(1/(2n)) = 1` every crossing is the flip. -/
theorem at_one (b c : Bool) (k l i j : Fin n) :
    (crossing (1 : Rˣ) n b c).val (k, l) (i, j) = if k = j ∧ l = i then 1 else 0 := by
  rw [crossing_apply]
  by_cases h : b = c
  · subst h
    rw [crossingMatrix_self_apply]
    simp
  · rw [crossingMatrix_apply_of_ne _ h]
    simp

/-- For `n = 2` the vector representation is its own dual: the orientations do not matter. -/
theorem two_strands (b c : Bool) : crossing v 2 b c = crossing v 2 true true := by
  by_cases h : b = c
  · subst h
    cases b <;> rfl
  · refine Units.ext (Matrix.ext ?_)
    rintro ⟨k, l⟩ ⟨i, j⟩
    rw [crossing_apply, crossing_apply, crossingMatrix_apply_of_ne _ h, crossingMatrix_self_apply]
    have h1 : v ^ (2 * 2) = v ^ 2 * v ^ 2 := by group
    have h2 : ((v ^ 2 : Rˣ) : R) * (((v ^ 2)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    rw [h1]
    generalize v ^ 2 = u at h2
    fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;> simp
    linear_combination (↑u⁻¹ * (↑u * ↑u - ↑u⁻¹ * ↑u⁻¹)) * h2

/-- A crossing of strands of opposite orientations is the inverse crossing of parallel strands,
with the second strand bent back by a cup and a cap. -/
theorem bend (b : Bool) (k l i j : Fin n) :
    (crossing v n b (!b)).val (k, l) (i, j) =
      ∑ s, ∑ t, cup v n (k, s) * (crossing v n b b)⁻¹.val (l, t) (s, i) * cap v n (t, j) := by
  have h1 : ∀ s, ∑ t, cup v n (k, s) * (crossing v n b b)⁻¹.val (l, t) (s, i) * cap v n (t, j) =
      cup v n (k, s) * (crossing v n b b)⁻¹.val (l, j.rev) (s, i) * cap v n (j.rev, j) := fun s =>
    Finset.sum_eq_single j.rev (fun t _ ht => by rw [cap, if_neg ht, mul_zero]) (by simp)
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_eq_single k.rev]
  · rw [crossing_rotate_snd, Bool.not_not, cup, cap, if_pos (Fin.rev_rev k).symm, if_pos rfl]
    have h2 : Skein.FramedWeb.arcConstant n v j * (Skein.FramedWeb.arcConstant n v k)⁻¹ =
        Skein.FramedWeb.arcConstant n v k.rev * (Skein.FramedWeb.arcConstant n v j.rev)⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, mul_right_comm, mul_comm _ (Skein.FramedWeb.arcConstant n v k),
        arcConstant_mul_rev, eq_mul_inv_iff_mul_eq, arcConstant_mul_rev]
    rw [h2, Units.val_mul]
    ring
  · intro s _ hs
    rw [cup, if_neg fun h : k = s.rev => hs (by rw [h, Fin.rev_rev]), zero_mul, zero_mul]
  · simp

/-- The value of a trivial circle is `(-1)^(n-1) [n]`. -/
theorem circle : ∑ x, cap v n x * cup v n x =
    (-1) ^ (n - 1) * QuantumGroup.qInt (v ^ (2 * n)) n := by
  generalize hq : v ^ (2 * n) = q
  have h1 : ∀ i : Fin n, ∑ j, cap v n (i, j) * cup v n (i, j) =
      (-1) ^ (n - 1) * ((q ^ ((n : ℤ) - 1 - 2 * (i.rev : ℤ)) : Rˣ) : R) := fun i => by
    rw [Finset.sum_eq_single i.rev]
    · have h2 : (i : ℤ) - (i.rev : ℤ) = ((n - 1 : ℕ) : ℤ) + 2 * -(i.rev : ℤ) := by
        rw [Fin.val_rev]
        omega
      have h3 : (n : ℤ) - 1 - 2 * (i.rev : ℤ) = ((n - 1 : ℕ) : ℤ) + 2 * -(i.rev : ℤ) := by
        have := i.isLt
        omega
      rw [cup, cap, if_pos (Fin.rev_rev i).symm, if_pos (Fin.rev_rev i).symm, mul_comm,
        ← Units.val_mul, arcConstant_mul_inv, h2, h3, zpow_add, zpow_add, zpow_mul, zpow_mul, hq,
        zpow_natCast, zpow_natCast, neg_pow, even_two.neg_zpow]
      push_cast
      ring
    · intro j _ hj
      rw [cup, if_neg fun h : i = j.rev => hj (by rw [h, Fin.rev_rev]), mul_zero]
    · simp
  have h4 : ∑ i : Fin n, ((q ^ ((n : ℤ) - 1 - 2 * (i.rev : ℤ)) : Rˣ) : R) =
      ∑ i : Fin n, ((q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) : Rˣ) : R) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum,
    QuantumGroup.qInt, Int.natAbs_natCast, h4,
    Fin.sum_univ_eq_sum_range fun k => ((q ^ ((n : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R)]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [Int.sign_natCast_of_ne_zero hn.ne', Int.cast_one, one_mul]

/-- A strand with a cup and a cap is straight, both ways. -/
theorem zigzag (i k : Fin n) :
    ∑ j, cup v n (i, j) * cap v n (j, k) = (if i = k then 1 else 0) ∧
      ∑ j, cap v n (i, j) * cup v n (j, k) = if i = k then 1 else 0 :=
  ⟨sum_cup_mul_cap v i k, sum_cap_mul_cup v i k⟩

/-- A cup on the right of a strand passes to its left. -/
theorem cup_passes (a b : Bool) (i p r w : Fin n) :
    ∑ t, ∑ k, ∑ j, (crossing v n a (!b)).val (r, w) (t, k) * (crossing v n a b).val (p, t) (i, j) *
      cup v n (j, k) = if w = i then cup v n (p, r) else 0 :=
  sum_crossing_mul_cup_right v a b i p r w

/-- Some values for `n = 3` and `q^(1/6) = 2`, so that `q = 64`, for strands of the same
orientation. The crossing is neither the flip nor its own inverse. -/
theorem same_values :
    (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true true).val (0, 0) (0, 0) = 16 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true true).val (1, 0) (0, 1) = 1 / 4 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true true).val (0, 1) (0, 1) = 4095 / 256 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true true).val (1, 0) (1, 0) = 0 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true true)⁻¹.val (0, 0) (0, 0) = 1 / 16 := by
  simp only [crossing_apply, crossing_inv_apply, crossingMatrix_self_apply]
  norm_num

/-- Some values for `n = 3` and `q^(1/6) = 2` for strands of opposite orientations: the conjugate
states `0` and `2` go to all pairs of conjugate states below. -/
theorem opposite_values :
    (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true false).val (2, 0) (0, 2) = 1 / 16 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true false).val (1, 1) (0, 2) = 4095 / 1024 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true false).val (0, 2) (0, 2) =
        -(4095 / 65536) ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true false).val (2, 0) (2, 0) = 0 ∧
      (crossing (Units.mk0 (2 : ℚ) two_ne_zero) 3 true false).val (0, 0) (0, 0) = 4 := by
  simp only [crossing_apply, crossingMatrix_apply_of_ne _ (show true ≠ false by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- The cup and the cap for `n = 2` and `q^(1/4) = 2`, so that `q = 16`. -/
theorem turning_values :
    cup (Units.mk0 (2 : ℚ) two_ne_zero) 2 (0, 1) = 2 ∧
      cup (Units.mk0 (2 : ℚ) two_ne_zero) 2 (1, 0) = -32 ∧
      cup (Units.mk0 (2 : ℚ) two_ne_zero) 2 (0, 0) = 0 ∧
      cap (Units.mk0 (2 : ℚ) two_ne_zero) 2 (0, 1) = -(1 / 32) ∧
      cap (Units.mk0 (2 : ℚ) two_ne_zero) 2 (1, 0) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cup, cap, Skein.FramedWeb.arcConstant] <;> norm_num

end Published3.SLnVector.CrossingSanity
