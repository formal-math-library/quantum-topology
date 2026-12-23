import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ChainProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelSum

/-!
# Chains and centres over the weights of the level

The sum over the weights of the level of the pairing, the twist to a framing and the vector of a
chain is the vector of the longer chain, and the sum over the weights of a product of chain vectors
over the power of the pairing with the staircase is the lattice sum of the sectors, both up to
elementary factors.

## Main results

* `Canon.sum_levelWeights_pairing_mul_chainVector`
* `Canon.exists_sum_levelWeights_chainVector_eq_latticeSum`
-/

noncomputable section

open Finset Canon.CartanDatum

namespace Canon

variable {m : ℕ}

theorem levelPairing_staircase_eq_zero {r : ℕ} (hr : 0 < r) {u : Fin (m + 1) → ℤ}
    {a b : Fin (m + 1)} (hab : a ≠ b) (h : (r : ℤ) ∣ u a - u b) :
    levelPairing r u (staircaseWeight (m + 1)) = 0 := by
  rw [levelPairing_staircase_eq_weilKernel]
  exact weilKernel_eq_zero 0 0 one_pos hr hab h

/-- One component of a chain summed over the weights of the level. -/
theorem sum_levelWeights_pairing_mul_chainVector {cs : List ℤ}
    (ht : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) (c : ℤ) {k r : ℕ} (hr : r = k + (m + 1))
    (v : Fin (m + 1) → ℤ) :
    chainVector m (c :: cs) r v = ((m + 1 : ℕ) : ℂ) ^ m * r * ∑ a ∈ levelWeights (m + 1) k,
      expPiI ((c : ℚ) * tracelessForm (levelVector a) (levelVector a) / r) *
        levelPairing r (levelVector a) v * chainVector m cs r (levelVector a) := by
  have hr0 : 0 < r := by omega
  have hq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  set G : (Fin (m + 1) → ℤ) → ℂ := fun l =>
    expPiI (((c : ℚ) * tracelessForm l l - 2 * tracelessForm l v) / r) * chainVector m cs r l
  rw [chainVector, sum_box_eq_sum_levelWeights hr (G := G) ?_ ?_ ?_]
  · congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [levelPairing, mul_sum, sum_mul, ← Equiv.sum_comp (Equiv.inv _)]
    refine sum_congr rfl fun σ _ => ?_
    simp only [G, Equiv.inv_apply, chainVector_comp_perm ht hr0, Equiv.Perm.sign_inv,
      tracelessForm_comp_perm]
    have hI : tracelessForm (levelVector a ∘ ⇑σ⁻¹) v = tracelessForm (levelVector a) (v ∘ ⇑σ) := by
      rw [← tracelessForm_comp_perm σ (levelVector a ∘ ⇑σ⁻¹) v]
      congr 1
      funext i
      simp
    rw [hI, show ((c : ℚ) * tracelessForm (levelVector a) (levelVector a) -
        2 * tracelessForm (levelVector a) (v ∘ ⇑σ)) / r =
      (c : ℚ) * tracelessForm (levelVector a) (levelVector a) / r +
        -(2 * tracelessForm (levelVector a) (v ∘ ⇑σ)) / r by ring, AddChar.map_add_eq_mul]
    ring
  · intro l d
    simp only [G, chainVector_add_const ht hr0, tracelessForm_smul_const_left,
      tracelessForm_comm _ (_ + fun _ => d)]
  · intro l b hb
    obtain ⟨z, hz⟩ := exists_tracelessForm_self_eq_two_mul hb
    simp only [G, chainVector_add_smul ht hr0 l hb]
    congr 1
    refine expPiI_eq_of_sub (c * (∑ i, l i * b i) + c * r * z - ∑ i, v i * b i) ?_
    rw [tracelessForm_add_smul_self, tracelessForm_add_left, tracelessForm_smul_left,
      tracelessForm_comm b v, hz, tracelessForm_of_sum_eq_zero l hb,
      tracelessForm_of_sum_eq_zero v hb]
    push_cast
    field_simp
    ring
  · intro l i j hij h
    simp only [G, chainVector_eq_zero ht hr0 hij h, mul_zero]

section Centre

variable {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (h : ℕ) (hs : 2 ≤ s + 2 * h)
  (hp : ∀ i, 0 < p i) (he : ∑ i, (q i : ℚ) / p i = 0)

include hp he in
/-- The centre summed over the weights of the level. -/
theorem exists_sum_levelWeights_chainVector_eq_latticeSum (hw : 0 < s + 2 * h - 2 ∨ 0 < s)
    (cs : Fin s → List ℤ) (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0).natAbs = p i ∧
      (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 = q i) :
    ∃ (C : ℂ) (κ : ℚ), C ≠ 0 ∧ ∀ k r : ℕ, r = k + (m + 1) →
      (r : ℂ) * ∑ a ∈ levelWeights (m + 1) k, (∏ i, chainVector m (cs i) r (levelVector a)) /
          levelPairing r (levelVector a) (staircaseWeight (m + 1)) ^ (s + 2 * h - 2) =
      C * (Real.sqrt r : ℂ) ^ (∑ i, (m + 2) * (cs i).length) * expPiI (κ / r) *
        SeifertSumData.latticeSum
          (fun j : Fin (m + 1) => SeifertSumData.sector (m + 1) h p q hs j) r := by
  obtain ⟨C, κ, hC, hsum⟩ :=
    exists_sum_box_chainVector_eq_latticeSum (m := m) p q h hs hp he cs ht hcol
  have hn : ((m + 1 : ℕ) : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  have hf : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ⟨C / (((m + 1 : ℕ) : ℂ) ^ m * ((m + 1).factorial : ℕ)), κ,
    div_ne_zero hC (mul_ne_zero hn hf), fun k r hr => ?_⟩
  have hr0 : 0 < r := by omega
  set F : (Fin (m + 1) → ℤ) → ℂ := fun l => (∏ i, chainVector m (cs i) r l) /
    levelPairing r l (staircaseWeight (m + 1)) ^ (s + 2 * h - 2)
  have hperm : ∀ (σ : Equiv.Perm (Fin (m + 1))) l, F (l ∘ σ) = F l := fun σ l => by
    have hsq : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp only [F, prod_congr rfl fun i (_ : i ∈ univ) => chainVector_comp_perm (ht i) hr0 l σ,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, levelPairing_comm r (l ∘ ⇑σ),
      levelPairing_comp_perm, mul_pow, levelPairing_comm r _ l]
    have hne : ((σ.sign : ℤ) : ℂ) ^ (s + 2 * h - 2) ≠ 0 :=
      pow_ne_zero _ (Int.cast_ne_zero.2 (Units.ne_zero _))
    rw [div_mul_eq_div_div, mul_div_right_comm]
    congr 1
    have h2 : ∀ x y : ℕ, ((σ.sign : ℤ) : ℂ) ^ (x + 2 * y) = ((σ.sign : ℤ) : ℂ) ^ x := fun x y => by
      rw [pow_add, pow_mul, sq, hsq, one_pow, mul_one]
    have e : ((σ.sign : ℤ) : ℂ) ^ s = ((σ.sign : ℤ) : ℂ) ^ (s + 2 * h - 2) := by
      rw [← h2 s h, ← h2 (s + 2 * h - 2) 1, Nat.mul_one, Nat.sub_add_cancel hs]
    rw [e, div_self hne, one_mul]
  have hG := sum_box_eq_sum_levelWeights hr (G := F) ?_ ?_ ?_
  · rw [hsum r hr0] at hG
    generalize ∑ i, (m + 2) * (cs i).length = e at hG ⊢
    simp only [hperm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum] at hG
    field_simp
    linear_combination -hG
  · intro l d
    simp only [F, prod_congr rfl fun i (_ : i ∈ univ) => chainVector_add_const (ht i) hr0 l d,
      levelPairing_add_const]
  · intro l b hb
    simp only [F, prod_congr rfl fun i (_ : i ∈ univ) => chainVector_add_smul (ht i) hr0 l hb,
      levelPairing_add_smul hr0 l _ hb]
  · intro l i j hij hd
    rcases hw with hw | hw
    · simp only [F, levelPairing_staircase_eq_zero hr0 hij hd, zero_pow hw.ne', div_zero]
    · have h0 : chainVector m (cs ⟨0, hw⟩) r l = 0 := chainVector_eq_zero (ht _) hr0 hij hd
      simp only [F, prod_eq_zero (f := fun i => chainVector m (cs i) r l) (mem_univ ⟨0, hw⟩) h0,
        zero_div]

end Centre

end Canon
