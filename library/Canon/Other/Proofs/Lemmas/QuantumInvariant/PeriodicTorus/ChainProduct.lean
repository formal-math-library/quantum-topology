import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ChainVector
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelPairing

/-!
# Products of the vectors of chains over the centre

Chain vectors have the symmetries of their kernels: periodicity, antisymmetry and, up to the sign
of the reversal, evenness. For Euler number zero the sum over a box of their product, divided by
the power of the pairing with the staircase of the centre, is a constant, a power of `√r` and
`exp (πi κ / r)` times the lattice sum of the sectors.

## Main results

* `Canon.weilKernel_neg_vector`
* `Canon.exists_sum_box_chainVector_eq_latticeSum`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

/-- The kernel of sector zero is even up to the sign of the reversal. -/
theorem weilKernel_neg_vector {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (q : ℤ)
    (l : Fin (m + 1) → ℤ) :
    weilKernel p q 0 r (-l) =
      ((Fin.revPerm (n := m + 1)).sign : ℂ) * weilKernel p q 0 r l := by
  rw [weilKernel, weilKernel, mul_sum, ← Equiv.sum_comp (Equiv.mulLeft Fin.revPerm)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  congr 1
  congr 1
  refine ((sum_vectorOfSum_map hp (j := 0) (j' := 0) (fun v => -v) (fun v => -v)
    (fun v hv => by simp [hv]) (fun v hv => by simp [hv]) (fun v => neg_neg v) (fun v => neg_neg v)
    (fun v b hb => ⟨-b, by simp [hb], by rw [smul_neg, neg_add]⟩)
    (fun v b hb => ⟨-b, by simp [hb], by rw [smul_neg, neg_add]⟩)
    (f := fun v => weilWave p q r (-l + (r : ℤ) • v)
      (staircaseWeight (m + 1) ∘ ⇑((Fin.revPerm : Equiv.Perm (Fin (m + 1))) * σ)))
    (fun v b hb => weilWave_add_smul q hp hr _ _ v b hb)).symm).trans (sum_congr rfl fun x _ => ?_)
  have e : staircaseWeight (m + 1) ∘ ⇑((Fin.revPerm : Equiv.Perm (Fin (m + 1))) * σ) =
      -(staircaseWeight (m + 1) ∘ σ) + fun _ => (m : ℤ) := by
    funext i
    have hi := (σ i).isLt
    simp only [staircaseWeight, Function.comp_apply, Equiv.Perm.coe_mul, Fin.revPerm_apply,
      Fin.val_rev, Pi.add_apply, Pi.neg_apply]
    omega
  have hneg : ∀ a b : Fin (m + 1) → ℤ, tracelessForm (-a) (-b) = tracelessForm a b :=
      fun a b => by
    rw [tracelessForm_neg_left, tracelessForm_comm a (-b), tracelessForm_neg_left, neg_neg,
      tracelessForm_comm]
  have hconst : ∀ (a b : Fin (m + 1) → ℤ) (c : ℤ),
      tracelessForm a (b + fun _ => c) = tracelessForm a b := fun a b c => by
    rw [tracelessForm_comm, tracelessForm_smul_const_left, tracelessForm_comm]
  rw [weilWave, weilWave, e, smul_neg, ← neg_add, hconst, hneg, hneg]

section Symmetries

variable {cs : List ℤ} (ht : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) {r : ℕ} (hr : 0 < r)

include ht hr

/-- The vector of a chain is antisymmetric. -/
theorem chainVector_comp_perm (u : Fin (m + 1) → ℤ) (π : Equiv.Perm (Fin (m + 1))) :
    chainVector m cs r (u ∘ π) = (π.sign : ℂ) * chainVector m cs r u := by
  obtain ⟨C, κ, -, hv⟩ := exists_chainVector_eq (m := m) cs ht
  rw [hv r hr, hv r hr,
    weilKernel_comp_perm _ _ (Int.natAbs_pos.2 (ht cs List.suffix_rfl)) hr u π]
  ring

/-- The vector of a chain does not see the diagonal. -/
theorem chainVector_add_const (u : Fin (m + 1) → ℤ) (c : ℤ) :
    chainVector m cs r (u + fun _ => c) = chainVector m cs r u := by
  obtain ⟨C, κ, -, hv⟩ := exists_chainVector_eq (m := m) cs ht
  rw [hv r hr, hv r hr, weilKernel_add_const]

/-- The vector of a chain is periodic in `r` times the vectors of sum zero. -/
theorem chainVector_add_smul (u : Fin (m + 1) → ℤ) {b : Fin (m + 1) → ℤ} (hb : ∑ i, b i = 0) :
    chainVector m cs r (u + (r : ℤ) • b) = chainVector m cs r u := by
  obtain ⟨C, κ, -, hv⟩ := exists_chainVector_eq (m := m) cs ht
  rw [hv r hr, hv r hr, weilKernel_add_smul _ _ (Int.natAbs_pos.2 (ht cs List.suffix_rfl)) hr u b,
    hb, add_zero]

/-- The vector of a chain vanishes on the walls of the alcoves. -/
theorem chainVector_eq_zero {u : Fin (m + 1) → ℤ} {a b : Fin (m + 1)} (hab : a ≠ b)
    (h : (r : ℤ) ∣ u a - u b) : chainVector m cs r u = 0 := by
  obtain ⟨C, κ, -, hv⟩ := exists_chainVector_eq (m := m) cs ht
  rw [hv r hr, weilKernel_eq_zero _ _ (Int.natAbs_pos.2 (ht cs List.suffix_rfl)) hr hab h,
    mul_zero]

/-- The vector of a chain is even up to the sign of the reversal. -/
theorem chainVector_neg (u : Fin (m + 1) → ℤ) :
    chainVector m cs r (-u) =
      ((Fin.revPerm (n := m + 1)).sign : ℂ) * chainVector m cs r u := by
  obtain ⟨C, κ, -, hv⟩ := exists_chainVector_eq (m := m) cs ht
  rw [hv r hr, hv r hr, weilKernel_neg_vector (Int.natAbs_pos.2 (ht cs List.suffix_rfl)) hr]
  ring

end Symmetries

section Product

variable {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (h : ℕ) (hs : 2 ≤ s + 2 * h)
  (hp : ∀ i, 0 < p i) (he : ∑ i, (q i : ℚ) / p i = 0)

include hp he in
/-- The box sum of the product of the chain vectors over the power of the centre is the lattice
sum of the sectors, up to elementary factors. -/
theorem exists_sum_box_chainVector_eq_latticeSum (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0).natAbs = p i ∧
      (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 = q i) :
    ∃ (C : ℂ) (κ : ℚ), C ≠ 0 ∧ ∀ r : ℕ, 0 < r →
      ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
        (∏ i, chainVector m (cs i) r fun k => (l k : ℤ)) /
          levelPairing r (fun k => (l k : ℤ)) (staircaseWeight (m + 1)) ^ (s + 2 * h - 2) =
      C * (Real.sqrt r : ℂ) ^ (∑ i, (m + 2) * (cs i).length) * expPiI (κ / r) *
        SeifertSumData.latticeSum
          (fun j : Fin (m + 1) => SeifertSumData.sector (m + 1) h p q hs j) r := by
  choose C κ hC hv using fun i => exists_chainVector_eq (m := m) (cs i) (ht i)
  set P := (univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2).card
  refine ⟨(∏ i, C i) / ((-Complex.I) ^ P) ^ (s + 2 * h - 2) * ((m + 1 : ℕ) : ℂ) ^ m, ∑ i, κ i,
    mul_ne_zero (div_ne_zero (prod_ne_zero_iff.2 fun i _ => hC i)
      (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero))))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))), fun r hr => ?_⟩
  rw [show ∀ a b c d e : ℂ, a * b * c * d * e = a * c * d * (b * e) from fun a b c d e => by ring,
    SeifertSumData.latticeSum_sector_eq p q h hs hp he hr, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [levelPairing_staircase_eq_weylSine, mul_pow, prod_congr rfl fun i _ => by
      rw [hv i r hr, (hcol i).1, (hcol i).2],
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_expPiI,
    ← sum_div, div_mul_eq_div_div]
  simp only [Int.cast_natCast]
  ring

end Product

end Canon
