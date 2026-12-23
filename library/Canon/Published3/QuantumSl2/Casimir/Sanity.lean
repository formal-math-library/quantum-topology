/-
Tests for the quantum Casimir element of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Published2.QuantumCasimir
import Canon.Published3.QuantumSl2.Casimir
import Canon.QuantumSl2.Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Tests for the quantum Casimir element

* The Casimir element commutes with `E`, `F` and `K`, and with the morphisms of weight modules.
* It acts on a vector of highest weight `l` by `casimirValue q l`, and on the simple module with
  `n + 1` weights by `casimirValue q n`.
* The value at `l` is that at `-l - 2`; when `q` is not a root of unity it tells the highest weights
  `l ≥ 0` apart.
* At `q = 2` the value of the trivial module is `10 / 9`.
* It is the image of a central element of the quantum group, divided by `(q - q⁻¹) ^ 2`.
-/

namespace Published3.QuantumSl2.CasimirSanity

open _root_.QuantumSl2 QuantumGroup

universe u

variable {k : Type u} [Field k] {q : kˣ}

theorem sub_inv_ne_zero (hq : (q : k) ^ 2 ≠ 1) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h
  refine hq ?_
  rw [pow_two]
  nth_rewrite 2 [sub_eq_zero.mp h]
  exact mul_inv_cancel₀ q.ne_zero

/-- The commutator of `E` and `F`. -/
theorem comm_eq (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    X.E * X.F = X.F * X.E + ((q : k) - (q : k)⁻¹)⁻¹ • (X.K - X.Kinv) := by
  have hd := sub_inv_ne_zero hq
  have h : X.K - X.Kinv = ((q : k) - (q : k)⁻¹) • (X.E * X.F - X.F * X.E) := by
    rw [X.comm]
    ext i j
    rw [Matrix.sub_apply, X.K_apply, X.Kinv_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← Units.val_inv_eq_inv_val, sub_inv_mul_qInt]
    · simp
  rw [h, smul_smul, inv_mul_cancel₀ hd, one_smul, add_sub_cancel]

/-- The Casimir element commutes with `E`. -/
theorem casimir_mul_E (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    casimir X * X.E = X.E * casimir X := by
  have hd := sub_inv_ne_zero hq
  have h0 := q.ne_zero
  rw [casimir, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, X.K_mul_E,
    X.Kinv_mul_E, ← Matrix.mul_assoc X.E, comm_eq hq, Matrix.add_mul, Matrix.smul_mul,
    Matrix.sub_mul, X.K_mul_E, X.Kinv_mul_E, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val]
  match_scalars <;> field_simp <;> ring

/-- The Casimir element commutes with `F`. -/
theorem casimir_mul_F (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    casimir X * X.F = X.F * casimir X := by
  have hd := sub_inv_ne_zero hq
  have h0 := q.ne_zero
  rw [casimir, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, X.K_mul_F,
    X.Kinv_mul_F, Matrix.mul_assoc X.F X.E, comm_eq hq, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_sub, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  match_scalars <;> field_simp <;> ring

/-- The Casimir element commutes with `K`. -/
theorem casimir_mul_K (X : WeightModuleB q) : casimir X * X.K = X.K * casimir X := by
  have h1 : X.K * (X.F * X.E) = X.F * X.E * X.K := by
    have h := WeightModuleB.K_mul_of_wt (X := X) (Y := X) (X.F * X.E) 0 fun i j hij => by
      rw [Matrix.mul_apply] at hij
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      rw [X.F_wt i l (left_ne_zero_of_mul hl), X.E_wt l j (right_ne_zero_of_mul hl)]
      ring
    rwa [zpow_zero, Units.val_one, one_smul] at h
  rw [casimir, Matrix.add_mul, Matrix.mul_add, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    X.K_mul_Kinv, X.Kinv_mul_K]

/-- The Casimir element commutes with the morphisms of weight modules. -/
theorem hom_mul_casimir {X Y : WeightModuleB q} (f : X ⟶ Y) :
    f.1 * casimir X = casimir Y * f.1 := by
  obtain ⟨hE, hF, hwt⟩ := f.2
  have hK := WeightModuleB.K_mul_of_wt f.1 0 fun i j h => (hwt i j h).trans (add_zero _).symm
  have hK' := WeightModuleB.Kinv_mul_of_wt f.1 0 fun i j h => (hwt i j h).trans (add_zero _).symm
  rw [zpow_zero, Units.val_one, one_smul] at hK
  rw [neg_zero, zpow_zero, Units.val_one, one_smul] at hK'
  rw [casimir, casimir, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hF, Matrix.mul_assoc,
    hE, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hK, hK']

/-- **The Casimir element on a highest weight vector.** -/
theorem casimir_mulVec (X : WeightModuleB q) {v : X.ι → k} {l : ℤ} (hE : X.E.mulVec v = 0)
    (hl : ∀ i, v i ≠ 0 → X.wt i = l) : (casimir X).mulVec v = casimirValue q l • v := by
  have hK : X.K.mulVec v = (q : k) ^ l • v := by
    ext i
    rw [WeightModuleB.K, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Units.val_zpow_eq_zpow_val]
    by_cases hv : v i = 0
    · rw [hv, mul_zero, mul_zero]
    · rw [hl i hv]
  have hK' : X.Kinv.mulVec v = (q : k) ^ (-l) • v := by
    ext i
    rw [WeightModuleB.Kinv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Units.val_zpow_eq_zpow_val]
    by_cases hv : v i = 0
    · rw [hv, mul_zero, mul_zero]
    · rw [hl i hv]
  rw [casimir, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero, zero_add,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hK, hK',
    casimirValue, zpow_add_one₀ q.ne_zero, zpow_sub_one₀ q.ne_zero]
  module

/-- **The Casimir element on the simple modules.** -/
theorem casimir_weylModule (hq : (q : k) ^ 2 ≠ 1) (n : ℕ) :
    casimir (weylModule q n) = casimirValue q n • 1 := by
  have hd := sub_inv_ne_zero hq
  have h0 := q.ne_zero
  have hint : ∀ m : ℤ, qInt q m = ((q : k) ^ m - (q : k) ^ (-m)) / ((q : k) - (q : k)⁻¹) := by
    intro m
    rw [eq_div_iff hd, mul_comm, ← Units.val_inv_eq_inv_val, sub_inv_mul_qInt,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  have hFE : ∀ i j : Fin (n + 1), ∑ m : Fin (n + 1),
      (if (i : ℕ) = m + 1 then qInt q ((m : ℕ) + 1 : ℤ) else 0) *
      (if (j : ℕ) = m + 1 then qInt q ((n : ℤ) - (m : ℕ)) else 0) =
      if i = j then qInt q (i : ℕ) * qInt q ((n : ℤ) - (i : ℕ) + 1) else 0 := by
    intro i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp
    · rw [Finset.sum_eq_single i.castSucc]
      · simp only [Fin.val_succ, Fin.val_castSucc, if_true, mul_ite, mul_zero]
        refine if_congr (by rw [Fin.ext_iff, Fin.val_succ]; exact eq_comm) ?_ rfl
        congr 2
        push_cast
        ring
      · intro m _ hm
        rw [if_neg, zero_mul]
        intro h
        exact hm (Fin.ext (by simpa using h.symm))
      · exact fun h => absurd (Finset.mem_univ _) h
  have hFE' : ∀ i j : (weylModule q n).ι, ((weylModule q n).F * (weylModule q n).E) i j =
      if i = j then qInt q (Fin.val (n := n + 1) i) * qInt q ((n : ℤ) - Fin.val (n := n + 1) i + 1)
      else 0 := fun i j => by
    rw [Matrix.mul_apply]
    exact hFE i j
  refine Matrix.ext fun i j => ?_
  rw [casimir, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, WeightModuleB.K_apply, WeightModuleB.Kinv_apply, Matrix.smul_apply,
    Matrix.one_apply, hFE']
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, if_pos hij, if_pos hij, hint, hint, casimirValue,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one]
    rw [show (weylModule q n).wt i = (n : ℤ) - 2 * Fin.val (n := n + 1) i from rfl]
    generalize (Fin.val (n := n + 1) i : ℤ) = m
    generalize (n : ℤ) = l
    have h1 : ∀ a b : ℤ, (q : k) ^ a * (q : k) ^ b = (q : k) ^ (a + b) := fun a b =>
      (zpow_add₀ h0 a b).symm
    have h2 : (q : k) * (q : k) ^ (l - 2 * m) = (q : k) ^ (l - 2 * m + 1) := by
      rw [zpow_add_one₀ h0, mul_comm]
    have h3 : (q : k)⁻¹ * (q : k) ^ (-(l - 2 * m)) = (q : k) ^ (-(l - 2 * m) - 1) := by
      rw [zpow_sub_one₀ h0, mul_comm]
    rw [h2, h3, div_mul_div_comm, ← pow_two, inv_mul_eq_div, ← add_div, sub_mul, mul_sub, mul_sub,
      h1, h1, h1, h1]
    congr 1
    rw [show m + (l - m + 1) = l + 1 by ring, show m + -(l - m + 1) = -(l - 2 * m) - 1 by ring,
      show -m + (l - m + 1) = l - 2 * m + 1 by ring, show -m + -(l - m + 1) = -l - 1 by ring]
    ring
  · rw [if_neg hij, if_neg hij, if_neg hij, if_neg hij]
    simp

/-- **Link.**  A weight module is a representation of the quantum group by matrices, which sends the
central element `Published2.QuantumCasimir.casimir q` to `(q - q⁻¹) ^ 2` times the Casimir
element. -/
theorem exists_algHom_casimir (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    ∃ ρ : QuantumSlTwo q →ₐ[k] Matrix X.ι X.ι k, ρ (QuantumSlTwo.E q) = X.E ∧
      ρ (QuantumSlTwo.F q) = X.F ∧ ρ (QuantumSlTwo.K q) = X.K ∧
        ρ (Published2.QuantumCasimir.casimir q) = ((q : k) - (q : k)⁻¹) ^ 2 • casimir X := by
  refine ⟨QuantumSlTwo.lift q X.E X.F X.K X.Kinv X.K_mul_Kinv X.Kinv_mul_K ?_ ?_ ?_,
    QuantumSlTwo.lift_E .., QuantumSlTwo.lift_F .., QuantumSlTwo.lift_K .., ?_⟩
  · rw [X.K_mul_E, Matrix.smul_mul, Matrix.mul_assoc, X.K_mul_Kinv, Matrix.mul_one]
    simp
  · rw [X.K_mul_F, Matrix.smul_mul, Matrix.mul_assoc, X.K_mul_Kinv, Matrix.mul_one]
    simp
  · rw [comm_eq hq, add_sub_cancel_left]
  · have hd := pow_ne_zero 2 (sub_inv_ne_zero hq)
    rw [Published2.QuantumCasimir.casimir, casimir, smul_add, smul_smul, mul_inv_cancel₀ hd,
      one_smul]
    simp only [map_add, map_smul, map_mul, QuantumSlTwo.lift_E, QuantumSlTwo.lift_F,
      QuantumSlTwo.lift_K, QuantumSlTwo.lift_Kinv]

/-- The Weyl group symmetry. -/
theorem casimirValue_neg_sub_two (q : kˣ) (l : ℤ) :
    casimirValue q (-l - 2) = casimirValue q l := by
  rw [casimirValue, casimirValue, show -l - 2 + 1 = -l - 1 by ring,
    show -(-l - 2) - 1 = l + 1 by ring, add_comm]

/-- When `q` is not a root of unity, the value determines the highest weight. -/
theorem casimirValue_injective (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {l m : ℤ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : casimirValue q l = casimirValue q m) : l = m := by
  have h0 := q.ne_zero
  have hq2 : (q : k) ^ 2 ≠ 1 := fun h2 => hq 2 two_ne_zero (Units.ext (by
    rw [Units.val_zpow_eq_zpow_val, zpow_ofNat, h2, Units.val_one]))
  have hone : ∀ n : ℤ, (q : k) ^ n = 1 → n = 0 := fun n hn => by
    by_contra hne
    exact hq n hne (Units.ext (by rw [Units.val_zpow_eq_zpow_val, hn, Units.val_one]))
  rw [casimirValue, casimirValue, div_left_inj' (pow_ne_zero 2 (sub_inv_ne_zero hq2)),
    show -l - 1 = -(l + 1) by ring, show -m - 1 = -(m + 1) by ring, zpow_neg, zpow_neg] at h
  have ha : (q : k) ^ (l + 1) ≠ 0 := zpow_ne_zero _ h0
  have hb : (q : k) ^ (m + 1) ≠ 0 := zpow_ne_zero _ h0
  have h1 : ((q : k) ^ (l + 1) - (q : k) ^ (m + 1)) *
      ((q : k) ^ (l + 1) * (q : k) ^ (m + 1) - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have h3 := hone (l - m) (by
      rw [show l - m = l + 1 - (m + 1) by ring, zpow_sub₀ h0, sub_eq_zero.1 h2, div_self hb])
    omega
  · have h3 := hone (l + 1 + (m + 1)) (by rw [zpow_add₀ h0, sub_eq_zero.1 h2])
    omega

/-- **Example.**  The value of the trivial module at `q = 2`. -/
theorem casimirValue_two : casimirValue (Units.mk0 (2 : ℚ) two_ne_zero) 0 = 10 / 9 := by
  norm_num [casimirValue]

end Published3.QuantumSl2.CasimirSanity
