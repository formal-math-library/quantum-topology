import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm

/-!
# The ribbon element of `U_√ℏ`

The sum defining the ribbon element converges, is `1` modulo `ℏ` and is invertible.

## Main results

* `Canon.FormalQuantumGroup.exists_isRibbonSum`: the ribbon element exists.
* `Canon.FormalQuantumGroup.IsRibbonSum.exists_inverse`: it is invertible.
-/

open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- An element that is `1` modulo `ℏ` is invertible. -/
theorem exists_inverse_one_add (y : RootPower a d n) :
    ∃ x : RootPower a d n, x * (1 + (X : PowerSeries k) ^ 2 • y) = 1 ∧
      (1 + (X : PowerSeries k) ^ 2 • y) * x = 1 := by
  obtain ⟨x, hx⟩ := exists_hasAdicSum (k := k) (fun m : ℕ ↦ 2 * m)
    (fun N ↦ (Set.finite_Iio N).subset fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hm ⊢; omega) fun m ↦ (-y) ^ m
  set t := (X : PowerSeries k) ^ 2 • (-y) with ht
  have hpow : ∀ m, t ^ m = (X : PowerSeries k) ^ (2 * m) • (-y) ^ m := fun m ↦ by
    rw [ht, smul_pow, ← pow_mul]
  simp only [← hpow] at hx
  rw [show 1 + (X : PowerSeries k) ^ 2 • y = 1 - t by rw [ht, smul_neg, sub_neg_eq_add]]
  refine ⟨x, ?_, ?_⟩ <;> refine sub_eq_zero.1 (rootPower_eq_zero _ fun N ↦ ?_) <;>
    obtain ⟨s, hs⟩ := hx N <;>
    obtain ⟨M, hM⟩ := (s ∪ range N).exists_nat_subset_range <;>
    obtain ⟨z, hz⟩ := hs (range M) (subset_union_left.trans hM)
  all_goals
    have hN : N ≤ 2 * M := by
      rcases N with _ | N
      · omega
      · have := mem_range.1 (hM (mem_union_right _ (self_mem_range_succ N))); omega
  · refine ⟨z * (1 - t) - (X : PowerSeries k) ^ (2 * M - N) • (-y) ^ M, ?_⟩
    rw [smul_sub, ← smul_mul_assoc, ← hz, smul_smul, ← pow_add,
      show N + (2 * M - N) = 2 * M by omega,
      ← hpow, sub_mul, geom_sum_mul_neg]
    abel
  · refine ⟨(1 - t) * z - (X : PowerSeries k) ^ (2 * M - N) • (-y) ^ M, ?_⟩
    rw [smul_sub, ← mul_smul_comm, ← hz, smul_smul, ← pow_add,
      show N + (2 * M - N) = 2 * M by omega,
      ← hpow, mul_sub, mul_neg_geom_sum]
    abel

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) (d) (w : List I)

/-- The ribbon element exists. -/
theorem exists_isRibbonSum (h : IsStandardData D d w) : ∃ r, IsRibbonSum D d w r := by
  obtain ⟨r, hr⟩ := exists_hasAdicSum (k := k) (fun m : Fin w.length → ℕ ↦ 2 * ∑ r, m r)
    (fun N ↦ (Set.Finite.pi fun _ ↦ Set.finite_Iic N).subset fun m hm r _ ↦ by
      have := single_le_sum (fun r _ ↦ Nat.zero_le (m r)) (mem_univ r)
      simp only [Set.mem_ofPred_eq] at hm
      simp only [Set.mem_Iic]
      omega)
    fun m ↦ HAdic.squareParameter (k := k) (claspFactor d w m) •
      rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w m 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 m)
  refine ⟨r, h, ?_⟩
  simp only [smul_smul, mul_comm (X ^ _ : PowerSeries k)] at hr
  exact hr

/-- The Cartan part of the ribbon element is `1` modulo `ℏ`. -/
theorem ribbonCartan_eq_one_add :
    ∃ y : FormalQuantumGroup D.a d, ribbonCartan D d w = 1 + (X : PowerSeries k) • y := by
  rw [ribbonCartan, K, ← map_mul]
  set u := expSeries (k := k) (∑ i, ((((-∑ r, D.wordRoot w r) i : ℤ) : k) * half d i) •
      (freeH i : Free I k)) *
    expSeries (k := k)
      (algebraMap ℚ k (-1 / 2) • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j •
        ((freeH i : Free I k) * freeH j)) with hu
  have h1 : constantCoeff u = 1 := by
    simp [hu, expSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_mul]
  refine ⟨mk D.a d (PowerSeries.mk fun m ↦ coeff (m + 1) u), ?_⟩
  rw [← pow_one (X : PowerSeries k), ← mk_X_pow_mul, pow_one, ← map_one (mk D.a d), ← map_add]
  congr 1
  rw [add_comm, ← map_one PowerSeries.C, ← h1]
  exact eq_X_mul_shift_add_const u

variable {D d w}

/-- The ribbon element is `1` modulo `ℏ`. -/
theorem IsRibbonSum.exists_eq_one_add {r : RootPower D.a d 1}
    (hr : IsRibbonSum D d w r) :
    ∃ y : RootPower D.a d 1, r = 1 + (X : PowerSeries k) ^ 2 • y := by
  classical
  obtain ⟨s, hs⟩ := hr.2 2
  obtain ⟨z, hz⟩ := hs (insert 0 s) (subset_insert _ _)
  obtain ⟨y₀, hy₀⟩ := ribbonCartan_eq_one_add d D w
  rw [sub_eq_iff_eq_add, ← insert_erase (mem_insert_self (0 : Fin w.length → ℕ) s),
    sum_insert (notMem_erase _ _)] at hz
  set E := (insert 0 s).erase (0 : Fin w.length → ℕ)
  refine ⟨z + rootLeg D.a d (0 : Fin 1) y₀ + ∑ m ∈ E,
    (HAdic.squareParameter (k := k) (claspFactor d w m) *
    X ^ (2 * ∑ r, m r - 2)) • rootLeg D.a d (0 : Fin 1)
      (pbwMonomial D d w m 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 m), ?_⟩
  rw [hz, smul_add, smul_add, smul_sum]
  have h0 : (HAdic.squareParameter (k := k) (claspFactor d w (0 : Fin w.length → ℕ)) *
      X ^ (2 * ∑ r : Fin w.length, (0 : Fin w.length → ℕ) r)) • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w 0 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 0) =
      1 + (X : PowerSeries k) ^ 2 • rootLeg D.a d (0 : Fin 1) y₀ := by
    simp [claspFactor, pbwMonomial_zero, hy₀, rootLeg_smul,
      show HAdic.squareParameter (k := k) (X : PowerSeries k) = X ^ 2 by
        simpa using HAdic.squareParameter_X_pow (k := k) (A := k) 1]
  have hE : ∀ m ∈ E, 2 ≤ 2 * ∑ r, m r := fun m hm ↦ by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 (mem_erase.1 hm).1
    have := single_le_sum (fun r _ ↦ Nat.zero_le (m r)) (mem_univ r)
    simp only [Pi.zero_apply] at hr
    omega
  rw [h0, sum_congr rfl fun m hm ↦ show (X : PowerSeries k) ^ 2 •
      (HAdic.squareParameter (k := k) (claspFactor d w m) * X ^ (2 * ∑ r, m r - 2)) •
        rootLeg D.a d (0 : Fin 1)
          (pbwMonomial D d w m 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 m) =
      (HAdic.squareParameter (k := k) (claspFactor d w m) * X ^ (2 * ∑ r, m r)) •
        rootLeg D.a d (0 : Fin 1)
          (pbwMonomial D d w m 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 m) by
    rw [smul_smul, mul_left_comm, ← pow_add, Nat.add_sub_cancel' (hE m hm)]]
  abel

/-- The ribbon element is invertible. -/
theorem IsRibbonSum.exists_inverse {r : RootPower D.a d 1} (hr : IsRibbonSum D d w r) :
    ∃ x, x * r = 1 ∧ r * x = 1 := by
  obtain ⟨y, rfl⟩ := hr.exists_eq_one_add
  exact exists_inverse_one_add y

end Canon.FormalQuantumGroup

end
