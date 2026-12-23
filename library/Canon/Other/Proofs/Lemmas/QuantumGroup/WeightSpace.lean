import Canon.Other.Proofs.QuantumGroup.WeightModule
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Weight spaces of modules over a quantum group

When `q` is not a root of unity, the scalars `q_i ^ μ i` determine the weight `μ`, so weight
spaces of different weights are independent; the generators `E i` and `F i` move weight spaces by
plus or minus a simple root.
-/

noncomputable section

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

variable (D) in
lemma zpow_qi_injective (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) :
    Function.Injective fun n : ℤ => (((q ^ D.d i) ^ n : kˣ) : k) := by
  refine Units.val_injective.comp (injective_zpow_iff_not_isOfFinOrder.2 fun h => ?_)
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact hq (D.d i * n) (Nat.mul_pos (D.d_pos i) hn) (by rw [pow_mul, e])

variable (D) in
lemma qi_sub_inv_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) :
    (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) ≠ 0 := fun h => by
  have e : (1 : ℤ) = -1 := zpow_qi_injective D hq i (by simpa using sub_eq_zero.1 h)
  omega

lemma smul_algebra_smul (u : QuantumGroup D.rootLattice q) (c : k) (v : V) :
    u • c • v = c • u • v :=
  ((Algebra.lsmul k k V) u).map_smul c v

/-- `E i` sends the weight space of `μ` to that of `μ + α i`. -/
lemma E_smul_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (i : I) :
    (E i : QuantumGroup D.rootLattice q) • v ∈
      weightSpace D q V (μ + D.weightLattice.root i) := by
  rw [mem_weightSpace] at hv ⊢
  intro j
  rw [smul_smul, Ki_mul_E, smul_assoc, mul_smul, hv j, smul_algebra_smul, smul_smul,
    ← Units.val_mul, ← zpow_add, Pi.add_apply, add_comm (μ j)]
  rfl

/-- `F i` sends the weight space of `μ` to that of `μ - α i`. -/
lemma F_smul_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (i : I) :
    (F i : QuantumGroup D.rootLattice q) • v ∈
      weightSpace D q V (μ - D.weightLattice.root i) := by
  rw [mem_weightSpace] at hv ⊢
  intro j
  rw [smul_smul, Ki_mul_F, smul_assoc, mul_smul, hv j, smul_algebra_smul, smul_smul,
    ← Units.val_mul, ← zpow_add, Pi.sub_apply, sub_eq_neg_add]
  rfl

/-- When `q` is not a root of unity, weight spaces of different weights are independent. -/
lemma iSupIndep_weightSpace (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    iSupIndep (weightSpace D q V) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v hv hsum μ hμ
    by_contra hne
    obtain ⟨ν, hν, hμν⟩ : ∃ ν ∈ s, ν ≠ μ := by
      by_contra hc
      push Not at hc
      rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hμ, hc⟩, Finset.sum_singleton] at hsum
      exact hne hsum
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hμν
    let c : (I → ℤ) → k := fun ρ =>
      (((q ^ D.d i) ^ ρ i : kˣ) : k) - (((q ^ D.d i) ^ ν i : kˣ) : k)
    have h0 : ∑ ρ ∈ s.erase ν, c ρ • v ρ = 0 := by
      have h1 : ∑ ρ ∈ s, c ρ • v ρ = 0 := by
        have h2 : ∑ ρ ∈ s, (Ki i : QuantumGroup D.rootLattice q) • v ρ = 0 := by
          rw [← Finset.smul_sum, hsum, smul_zero]
        simp only [c, sub_smul, Finset.sum_sub_distrib]
        rw [← Finset.smul_sum, hsum, smul_zero, sub_zero, ← h2]
        exact Finset.sum_congr rfl fun ρ hρ => (mem_weightSpace.1 (hv ρ hρ) i).symm
      rw [← Finset.add_sum_erase _ _ hν] at h1
      simpa [c] using h1
    have hcv := ih (s.erase ν) (Finset.erase_ssubset hν) (fun ρ => c ρ • v ρ)
      (fun ρ hρ => Submodule.smul_mem _ _ (hv ρ (Finset.mem_of_mem_erase hρ))) h0 μ
      (Finset.mem_erase.2 ⟨fun e => hμν e.symm, hμ⟩)
    rcases smul_eq_zero.1 hcv with h | h
    · exact hi (zpow_qi_injective D hq i (sub_eq_zero.1 h)).symm
    · exact hne h

/-- A vector of two different weights is zero. -/
lemma eq_zero_of_mem_weightSpace (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {μ ν : I → ℤ} (h : μ ≠ ν)
    {v : V} (h₁ : v ∈ weightSpace D q V μ) (h₂ : v ∈ weightSpace D q V ν) : v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e := (mem_weightSpace.1 h₁ i).symm.trans (mem_weightSpace.1 h₂ i)
  by_contra hv
  exact hi (zpow_qi_injective D hq i (smul_left_injective k hv e))

end Canon.QuantumGroup
