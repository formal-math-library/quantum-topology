/-
The cut state sum of 7₃ is its reduced sum.
-/
import Canon.Lemmas.Braid.Basic
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.InnerSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Reduction

/-!
# The cut state sum of the knot `7₃` is its reduced sum

A word conjugate to that of the data has four free labels `A ≤ B` and `D ≤ C ≤ B`.  The sum over
`A` and the sum over the triangle `(B - C, C - D, D)` are changed by the two identities of the
q-series into those of the data, so the state sum is `q⁻²` times the reduced sum.

## Main definitions

* `VolumeConjecture.Expansion.SevenThree.sumWord`: the conjugate word.
* `VolumeConjecture.Expansion.SevenThree.labelling`: the labels in the free variables.

## Main results

* `VolumeConjecture.Expansion.SevenThree.stateSum_eq`: the state sum of the word of the data is
  the reduced sum.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenThree

/-- A word conjugate to the word of the data. -/
def sumWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, false)]

/-- The labels of the closed strands and the jumps, in the free variables. -/
def labelling (x : Fin 4 → ℤ) : (Fin 2 → ℤ) × (Fin 8 → ℤ) :=
  (![x 0, x 1], ![0, 0, x 2, x 3, x 1 - x 2 + x 3, 0, 0, x 1 - x 0])

/-- The free variables among the labels and jumps. -/
def freeVariable : Fin 4 → Fin 2 ⊕ Fin 8 :=
  ![.inl 0, .inl 1, .inr 2, .inr 3]

/-- The labels of a path are those of its free variables. -/
theorem labelling_eq {N : ℕ} (a : Fin 2 → ℤ) (k : Fin 8 → ℤ) (_ : InRange N a)
    (hk : InRange N k) (h : IsPath N sumWord k (Fin.cons 0 a) (Fin.cons 0 a)) :
    labelling (fun i => Sum.elim a k (freeVariable i)) = (a, k) := by
  rw [show (Fin.cons 0 a : Fin 3 → ℤ) = ![0, a 0, a 1] from
    funext fun i => by fin_cases i <;> rfl] at h
  simp [IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ, funext_iff]
    at h hk
  simp only [labelling, freeVariable, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp <;> omega

variable {N : ℕ}

/-- A summand of the state sum in the free variables. -/
theorem stateTerm_labelling [NeZero N] (a b c d : ℕ) (ha : a < N) (hb : b < N) (hc : c < N)
    (hd : d < N) :
    stateTerm N sumWord (labelling ![(a : ℤ), b, c, d]).1 (labelling ![(a : ℤ), b, c, d]).2 =
      if a ≤ b ∧ d ≤ c ∧ c ≤ b then
        phaseFactor N b (2 * a + 2 * (a * a) - 3 * b - b * b - 4 * b * c + 4 * (c * c) -
            4 * c * d + 2 * (d * d)) *
          (rootPoch N b ^ 4 * rootPoch N c * rootPoch N ((b : ℤ) - c + d) /
            (rootPoch N a ^ 2 * rootPoch N ((b : ℤ) - a) * rootPoch N ((b : ℤ) - c) ^ 2 *
              rootPoch N ((c : ℤ) - d) ^ 2 * rootPoch N d))
      else 0 := by
  unfold stateTerm
  by_cases hr : a ≤ b ∧ d ≤ c ∧ c ≤ b
  · obtain ⟨h1, h2, h3⟩ := hr
    rw [if_pos, if_pos (show a ≤ b ∧ d ≤ c ∧ c ≤ b from ⟨h1, h2, h3⟩)]
    · simp [labelling, pathWeight, preState, sumWord, letterSign]
      simp (disch := omega) only [crossingWeight_pos_eq, crossingWeight_neg_eq]
      rw [root_zpow_eq_phaseFactor]
      simp only [phaseFactor_mul_mul]
      rw [← mul_assoc, phaseFactor_mul]
      congr 1
      · refine phaseFactor_congr ?_ ?_
        · rw [Int.even_iff]
          omega
        · ring
      · simp [rootPoch_zero]
        field_simp (disch := exact rootPoch_ne_zero (by omega))
    · simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
        funext_iff]
      omega
  · rw [if_neg hr, if_neg]
    intro h
    apply hr
    simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
      funext_iff] at h
    omega

/-- Scalars invert by their exponents. -/
theorem phaseFactor_inv (a b : ℤ) : (phaseFactor N a b)⁻¹ = phaseFactor N (-a) (-b) := by
  rw [phaseFactor, phaseFactor, mul_inv, zpow_neg, zpow_neg]

/-- The symbol in `q` from that in `q⁻¹`. -/
theorem qPochhammer_root_eq (n : ℕ) :
    qPochhammer (root N) n =
      phaseFactor N n (n * (n + 1)) * qPochhammer (root N)⁻¹ n := by
  have h := rootPochBar_eq (N := N) (Int.natCast_nonneg n)
  simp only [rootPochBar, rootPoch, Int.toNat_natCast] at h
  rw [h, ← mul_assoc, phaseFactor_mul]
  simp [phaseFactor, ← two_mul, zpow_mul]

/-- A power of `q⁻¹` as a scalar. -/
theorem inv_root_pow_eq_phaseFactor (k : ℕ) : (root N)⁻¹ ^ k = phaseFactor N 0 (-2 * k) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, root_zpow_eq_phaseFactor, mul_neg, neg_mul]

/-- A power of a sign as a scalar. -/
theorem neg_one_pow_mul_phaseFactor (k : ℕ) (a b : ℤ) :
    (-1) ^ k * phaseFactor N a b = phaseFactor N (k + a) b := by
  rw [phaseFactor, phaseFactor, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_assoc]

/-- The sum over the first label. -/
theorem sum_first [NeZero N] {B : ℕ} (hB : B < N) :
    ∑ p ∈ antidiagonal B, phaseFactor N 0 (2 * p.1 + 2 * (p.1 * p.1)) /
        (qPochhammer (root N) p.1 ^ 2 * qPochhammer (root N) p.2) =
      (qPochhammer (root N) B)⁻¹ * ∑ p ∈ antidiagonal B,
        phaseFactor N p.2 (p.2 * (p.2 + 1)) / qPochhammer (root N) p.1 := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have h := sum_sq_div_qPochhammer_eq hq (M := B) (c := 0) (by omega) (root N)
  simp only [pow_zero, inv_one, mul_one, add_zero, zero_mul] at h
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a e => root N ^ (a * a) * root N ^ a /
      (qPochhammer (root N) a * qPochhammer (root N) a * qPochhammer (root N) e)),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j a => (-1) ^ j *
      root N ^ (j + 1).choose 2 * (∏ r ∈ range j, (1 - root N * root N ^ r)) /
      (qPochhammer (root N) j * qPochhammer (root N) a))] at h
  refine Eq.trans (sum_congr rfl fun p _ => ?_) (h.trans ?_)
  · rw [← pow_add, ← zpow_natCast (root N), root_zpow_eq_phaseFactor, sq]
    congr 2
    push_cast
    ring
  rw [div_eq_mul_inv, mul_comm, ← HasAntidiagonal.map_swap_antidiagonal, sum_map,
    HasAntidiagonal.map_swap_antidiagonal]
  refine congrArg _ (sum_congr rfl fun p hp => ?_)
  rw [mem_antidiagonal] at hp
  simp only [Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap]
  rw [show ∏ r ∈ range p.2, (1 - root N * root N ^ r) = qPochhammer (root N) p.2 from
      prod_congr rfl fun r _ => by rw [pow_succ'],
    ← zpow_natCast (root N), root_zpow_eq_phaseFactor, neg_one_pow_mul_phaseFactor, add_zero,
    mul_comm (2 : ℤ), choose_two_succ_mul_two]
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show p.2 < N by omega)
  field_simp

/-- The sum over the triangle. -/
theorem sum_triangle [NeZero N] {B : ℕ} (hB : B < N) :
    ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
      phaseFactor N B (-(3 * B) - B * B - 4 * B * p.2 + 4 * (p.2 * p.2) - 4 * p.2 * r.2 +
          2 * (r.2 * r.2)) *
        (qPochhammer (root N) B ^ 4 * qPochhammer (root N) p.2 *
            qPochhammer (root N) (p.1 + r.2) /
          (qPochhammer (root N) p.1 ^ 2 * qPochhammer (root N) r.1 ^ 2 *
            qPochhammer (root N) r.2)) =
      ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
        phaseFactor N ((B : ℤ) + r.2) (-((B : ℤ) * B) - B -
            (2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1)) + r.2 * (r.2 + 1)) *
          (qPochhammer (root N) B ^ 3 /
            (qPochhammer (root N) r.1 * qPochhammer (root N) r.2)) := by
  have hq := (isPrimitiveRoot_root (NeZero.ne N)).inv
  have hB0 := Canon.Kashaev.qPochhammer_ne_zero (isPrimitiveRoot_root (NeZero.ne N)) hB
  have hB1 := Canon.Kashaev.qPochhammer_ne_zero hq hB
  have h := qPochhammer_mul_sum_triangle hq hB
  rw [mul_comm, ← eq_div_iff hB1] at h
  set c := phaseFactor N 0 (-2 * (B : ℤ) - 2 * (B * B)) * qPochhammer (root N) B ^ 4 with hc
  calc _ = c * ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
        (root N)⁻¹ ^ (p.1 + r.1 + p.1 * r.1) *
          (qPochhammer (root N)⁻¹ (p.1 + r.2) * qPochhammer (root N)⁻¹ p.2) /
          (qPochhammer (root N)⁻¹ p.1 ^ 2 * qPochhammer (root N)⁻¹ r.1 ^ 2 *
            qPochhammer (root N)⁻¹ r.2) := by
        simp only [mul_sum]
        refine sum_congr rfl fun p hp => sum_congr rfl fun r hr => ?_
        rw [mem_antidiagonal] at hp hr
        rw [qPochhammer_root_eq p.2, qPochhammer_root_eq (p.1 + r.2), qPochhammer_root_eq p.1,
          qPochhammer_root_eq r.1, qPochhammer_root_eq r.2, inv_root_pow_eq_phaseFactor, hc]
        set R := qPochhammer (root N) B ^ 4 * (qPochhammer (root N)⁻¹ (p.1 + r.2) *
          qPochhammer (root N)⁻¹ p.2) / (qPochhammer (root N)⁻¹ p.1 ^ 2 *
            qPochhammer (root N)⁻¹ r.1 ^ 2 * qPochhammer (root N)⁻¹ r.2) with hR
        simp only [mul_pow, mul_assoc]
        refine Eq.trans (b := phaseFactor N B (-(3 * B) - B * B - 4 * B * p.2 + 4 * (p.2 * p.2) -
            4 * p.2 * r.2 + 2 * (r.2 * r.2)) * phaseFactor N p.2 (p.2 * (p.2 + 1)) *
          phaseFactor N ↑(p.1 + r.2) (↑(p.1 + r.2) * (↑(p.1 + r.2) + 1)) *
          (phaseFactor N p.1 (p.1 * (p.1 + 1)) ^ 2 * phaseFactor N r.1 (r.1 * (r.1 + 1)) ^ 2 *
            phaseFactor N r.2 (r.2 * (r.2 + 1)))⁻¹ * R) (by rw [hR]; ring_nf) ?_
        refine Eq.trans (b := phaseFactor N 0 (-2 * (B : ℤ) - 2 * (B * B)) *
          phaseFactor N 0 (-2 * ↑(p.1 + r.1 + p.1 * r.1)) * R) ?_ (by rw [hR]; ring)
        congr 1
        simp only [sq, phaseFactor_inv, phaseFactor_mul]
        refine phaseFactor_congr ?_ ?_
        · rw [Int.even_iff]
          push_cast
          omega
        · subst hp
          rw [← hr]
          push_cast
          ring
    _ = _ := by
        rw [h, hc]
        simp only [mul_sum, sum_div]
        refine sum_congr rfl fun p hp => sum_congr rfl fun r hr => ?_
        rw [mem_antidiagonal] at hp hr
        rw [inv_root_pow_eq_phaseFactor, neg_one_pow_mul_phaseFactor, qPochhammer_root_eq B,
          qPochhammer_root_eq r.1, qPochhammer_root_eq r.2]
        have e := choose_two_succ_mul_two r.1
        rw [Nat.choose_succ_succ', Nat.choose_one_right] at e
        simp only [div_eq_mul_inv, mul_inv, phaseFactor_inv]
        rw [show phaseFactor N (r.1 + 0) (-2 * ((p.1 * p.1 + p.1 + r.1.choose 2 +
            (p.1 + 1) * r.1 : ℕ) : ℤ)) =
          phaseFactor N r.1 (-(2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1) + r.1 * (r.1 + 1)))
          from phaseFactor_congr (by simp) (by push_cast at e ⊢; linarith)]
        have hb : qPochhammer (root N)⁻¹ B * (qPochhammer (root N)⁻¹ B)⁻¹ = 1 := mul_inv_cancel₀ hB1
        set R := qPochhammer (root N) B ^ 3 * ((qPochhammer (root N)⁻¹ r.1)⁻¹ *
          (qPochhammer (root N)⁻¹ r.2)⁻¹) with hR
        refine Eq.trans (b := phaseFactor N 0 (-2 * (B : ℤ) - 2 * (B * B)) *
          phaseFactor N B (B * (B + 1)) * phaseFactor N r.1
            (-(2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1) + r.1 * (r.1 + 1))) * R) ?_ ?_
        · rw [hR, qPochhammer_root_eq B]
          linear_combination (phaseFactor N 0 (-2 * (B : ℤ) - 2 * (B * B)) *
            (phaseFactor N B (B * (B + 1)) * qPochhammer (root N)⁻¹ B) ^ 3 *
            phaseFactor N B (B * (B + 1)) * phaseFactor N r.1
              (-(2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1) + r.1 * (r.1 + 1))) *
            ((qPochhammer (root N)⁻¹ r.1)⁻¹ * (qPochhammer (root N)⁻¹ r.2)⁻¹)) * hb
        refine Eq.trans (b := phaseFactor N ((B : ℤ) + r.2) (-((B : ℤ) * B) - B -
              (2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1)) + r.2 * (r.2 + 1)) *
            (phaseFactor N (-r.1) (-(r.1 * (r.1 + 1))) *
              phaseFactor N (-r.2) (-(r.2 * (r.2 + 1)))) * R) ?_
          (by rw [hR, qPochhammer_root_eq B]; ring)
        congr 1
        simp only [phaseFactor_mul]
        refine phaseFactor_congr ?_ ?_
        · rw [Int.even_iff]
          omega
        · ring

/-- The summand of the data by symbols and scalars. -/
theorem summand_eq_phaseFactor [NeZero N] (a b c d : ℕ) :
    sumData.summand N ![(a : ℤ), b, c, d] =
      phaseFactor N ((a : ℤ) + 2 * b - 3 * c - 2 * d) ((a : ℤ) * a - 2 * a * b - 2 * (b * b) +
          4 * b * c + 2 * b * d - c * c - 2 * c * d - a - 2 * b + 3 * c + 2 * d) *
        (qPochhammer (root N) b ^ 2 / (qPochhammer (root N) a * qPochhammer (root N) c *
          qPochhammer (root N) d)) := by
  rw [summand_eq, mul_comm]
  congr 1
  refine exp_phase_eq_phaseFactor (NeZero.ne N) ?_
  push_cast
  ring

/-- The state sum of the conjugate word is the reduced sum. -/
theorem stateSum_sumWord [NeZero N] :
    stateSum N sumWord =
      (root N) ^ (-2 : ℤ) * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  classical
  rw [stateSum_eq_sum_param sumWord freeVariable labelling labelling_eq fun x => funext fun i =>
      by fin_cases i <;> rfl]
  congr 1
  · have e : ((2 : ℕ) : ℤ) - ColoredJones.wordExponent sumWord = 2 * (-2) := by
      simp [ColoredJones.wordExponent, sumWord]
    rw [e, zpow_mul, zpow_ofNat, neg_sq, ← zpow_natCast, ← zpow_mul, ← quarterUnit_zpow_two_mul,
      ← quarterUnit_zpow_four_mul]
    norm_num
  have hlab : ∀ x : Fin 4 → Fin N,
      intLabels x = ![((x 0 : ℕ) : ℤ), (x 1 : ℕ), (x 2 : ℕ), (x 3 : ℕ)] := fun x =>
    funext fun i => by fin_cases i <;> rfl
  simp only [hlab, stateTerm_labelling, Fin.is_lt, ← sum_filter]
  set T : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℂ := fun B s p r =>
    phaseFactor N 0 (2 * s.1 + 2 * (s.1 * s.1)) /
        (qPochhammer (root N) s.1 ^ 2 * qPochhammer (root N) s.2) *
      (phaseFactor N B (-(3 * B) - B * B - 4 * B * p.2 + 4 * (p.2 * p.2) - 4 * p.2 * r.2 +
          2 * (r.2 * r.2)) *
        (qPochhammer (root N) B ^ 4 * qPochhammer (root N) p.2 *
            qPochhammer (root N) (p.1 + r.2) /
          (qPochhammer (root N) p.1 ^ 2 * qPochhammer (root N) r.1 ^ 2 *
            qPochhammer (root N) r.2)))
  set D : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℂ := fun B s p r =>
    sumData.summand N ![(s.1 : ℤ), B, r.2, r.1]
  trans ∑ B ∈ range N, ∑ s ∈ antidiagonal B, ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
      T B s p r
  · simp only [sum_sigma']
    refine sum_bij'
      (fun x _ => ⟨(x 1).val, ((x 0).val, (x 1).val - (x 0).val),
        ((x 1).val - (x 2).val, (x 2).val), ((x 2).val - (x 3).val, (x 3).val)⟩)
      (fun y hy => ![Fin.ofNat N y.2.1.1, Fin.ofNat N y.1, Fin.ofNat N y.2.2.1.2,
        Fin.ofNat N y.2.2.2.2]) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_sigma, mem_range, mem_antidiagonal] at hx ⊢
      exact ⟨(x 1).isLt, by omega, by omega, by omega⟩
    · rintro ⟨B, ⟨a, j⟩, ⟨P, C⟩, ⟨M, d⟩⟩ hy
      simp only [mem_filter, mem_sigma, mem_range, mem_antidiagonal, mem_univ, true_and] at hy ⊢
      obtain ⟨h0, h1, h2, h3⟩ := hy
      simp [Fin.ofNat, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (show a < N by omega),
        Nat.mod_eq_of_lt (show C < N by omega), Nat.mod_eq_of_lt (show d < N by omega)]
      omega
    · intro x hx
      funext i
      fin_cases i <;> simp
    · rintro ⟨B, ⟨a, j⟩, ⟨P, C⟩, ⟨M, d⟩⟩ hy
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hy
      obtain ⟨h0, h1, h2, h3⟩ := hy
      simp [Fin.ofNat, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (show a < N by omega),
        Nat.mod_eq_of_lt (show C < N by omega), Nat.mod_eq_of_lt (show d < N by omega)]
      omega
    · intro x hx
      simp only [mem_filter] at hx
      obtain ⟨-, h1, h2, h3⟩ := hx
      simp only [T]
      rw [show ((x 1 : ℕ) : ℤ) - (x 0 : ℕ) = (((x 1 : ℕ) - (x 0 : ℕ) : ℕ) : ℤ) by omega,
        show ((x 1 : ℕ) : ℤ) - (x 2 : ℕ) + (x 3 : ℕ) =
          (((x 1 : ℕ) - (x 2 : ℕ) + (x 3 : ℕ) : ℕ) : ℤ) by omega,
        show ((x 1 : ℕ) : ℤ) - (x 2 : ℕ) = (((x 1 : ℕ) - (x 2 : ℕ) : ℕ) : ℤ) by omega,
        show ((x 2 : ℕ) : ℤ) - (x 3 : ℕ) = (((x 2 : ℕ) - (x 3 : ℕ) : ℕ) : ℤ) by omega]
      simp only [rootPoch, Int.toNat_natCast, div_eq_mul_inv, mul_inv]
      rw [show phaseFactor N (x 1 : ℕ) _ = phaseFactor N 0 _ *
        phaseFactor N (x 1 : ℕ) _ from (phaseFactor_congr (by simp) (by ring)).trans
          (phaseFactor_mul 0 (2 * ((x 0 : ℕ) : ℤ) + 2 * ((x 0 : ℕ) * (x 0 : ℕ))) ((x 1 : ℕ) : ℤ)
            (-(3 * ((x 1 : ℕ) : ℤ)) - (x 1 : ℕ) * (x 1 : ℕ) - 4 * (x 1 : ℕ) * (x 2 : ℕ) +
              4 * ((x 2 : ℕ) * (x 2 : ℕ)) - 4 * (x 2 : ℕ) * (x 3 : ℕ) +
              2 * ((x 3 : ℕ) * (x 3 : ℕ)))).symm]
      ring
  trans ∑ B ∈ range N, ∑ s ∈ antidiagonal B, ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
      D B s p r
  · refine sum_congr rfl fun B hB => ?_
    rw [mem_range] at hB
    simp only [T]
    simp only [← mul_sum]
    rw [← sum_mul, sum_triangle hB, sum_first hB]
    simp only [mul_sum, sum_mul]
    refine (sum_congr rfl fun p _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun s hs =>
      sum_congr rfl fun p hp => sum_congr rfl fun r hr => ?_))
    rw [mem_antidiagonal] at hs hp hr
    simp only [D]
    rw [summand_eq_phaseFactor, show phaseFactor N ((s.1 : ℤ) + 2 * B - 3 * r.2 - 2 * r.1) _ =
        phaseFactor N s.2 (s.2 * (s.2 + 1)) * phaseFactor N ((B : ℤ) + r.2)
          (-((B : ℤ) * B) - B - (2 * (p.1 * p.1) + 2 * p.1 + 2 * (p.1 * r.1)) + r.2 * (r.2 + 1))
      from (phaseFactor_congr ?_ ?_).trans (phaseFactor_mul _ _ _ _).symm]
    · have := Canon.Kashaev.qPochhammer_ne_zero (isPrimitiveRoot_root (NeZero.ne N)) hB
      field_simp
    · rw [Int.even_iff]
      omega
    · rw [show ((s.2 : ℕ) : ℤ) = B - s.1 by omega, show ((p.1 : ℕ) : ℤ) = B - r.2 - r.1 by omega]
      ring
  simp only [sum_sigma']
  refine sum_bij'
    (fun y _ => ![(y.2.1.1 : ℤ), y.1, y.2.2.2.2, y.2.2.2.1])
    (fun k _ => ⟨(k 1).toNat, ((k 0).toNat, (k 1).toNat - (k 0).toNat),
      ((k 1).toNat - (k 2).toNat - (k 3).toNat, (k 2).toNat + (k 3).toNat),
      ((k 3).toNat, (k 2).toNat)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, ⟨a, j⟩, ⟨n, y⟩, ⟨d, c⟩⟩ hy
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hy
    simp [mem_indices]
    omega
  · intro k hk
    rw [mem_indices] at hk
    simp only [mem_sigma, mem_range, mem_antidiagonal]
    omega
  · rintro ⟨B, ⟨a, j⟩, ⟨n, y⟩, ⟨d, c⟩⟩ hy
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hy
    simp
    omega
  · intro k hk
    rw [mem_indices] at hk
    funext i
    fin_cases i <;> simp <;> omega
  · intro y _
    rfl

/-- The conjugate word is conjugate to the word of the data by the half twist. -/
theorem normalized_braidWord (N : ℕ) :
    ColoredJones.normalized N 3 braidWord = ColoredJones.normalized N 3 sumWord := by
  set u : List (Fin (3 - 1) × Bool) := [(0, true), (1, true), (0, true)] with hu
  set u' : List (Fin (3 - 1) × Bool) := [(0, false), (1, false), (0, false)] with hu'
  set v : List (Fin (3 - 1) × Bool) := [(1, true), (0, true), (0, true), (0, true), (0, true),
    (0, true), (1, true), (0, false)] with hv
  have hrot : ColoredJones.normalized N 3 braidWord = ColoredJones.normalized N 3 v :=
    ColoredJones.normalized_append_comm N 3 [(0, true), (0, true), (0, true), (0, true), (0, true),
      (1, true), (0, false)] [(1, true)]
  have h3 : (Braid.BraidGroup.σ 0 : Braid.BraidGroup 3) * Braid.BraidGroup.σ 1 *
      Braid.BraidGroup.σ 0 = Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 * Braid.BraidGroup.σ 1 :=
    Braid.BraidGroup.σ_braid (by decide)
  set x : Braid.BraidGroup 3 := Braid.BraidGroup.σ 0
  set y : Braid.BraidGroup 3 := Braid.BraidGroup.σ 1
  have hx : MulAut.conj (x * y * x) x = y := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    calc x * y * x * x = y * x * y * x := by rw [h3]
      _ = y * (x * y * x) := by group
  have hy : MulAut.conj (x * y * x) y = x := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    calc x * y * x * y = x * (y * x * y) := by group
      _ = x * (x * y * x) := by rw [h3]
  have hswap : MulAut.conj (x * y * x) (y * x * x * x * x * x * y * x⁻¹) =
      x * y * y * y * y * y * x * y⁻¹ := by
    simp only [map_mul (MulAut.conj (x * y * x)), map_inv (MulAut.conj (x * y * x)), hx, hy]
  have hconj : Braid.BraidGroup.mk 3 (FreeGroup.mk ((u ++ v) ++ u')) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk sumWord) := by
    rw [MulAut.conj_apply] at hswap
    simpa [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk, hu, hv, hu', sumWord, x, y,
      mul_assoc] using hswap
  have hcancel : Braid.BraidGroup.mk 3 (FreeGroup.mk (u' ++ (u ++ v))) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk v) := by
    rw [Braid.BraidGroup.mk_eq_lift, hu, hv, hu']
    simp [FreeGroup.lift_mk]
  rw [hrot, ← ColoredJones.normalized_congr N 3 hcancel, ColoredJones.normalized_append_comm,
    ColoredJones.normalized_congr N 3 hconj]

/-- **The state sum is the reduced sum.** -/
theorem stateSum_eq [NeZero N] :
    stateSum N braidWord =
      root N ^ (-2 : ℤ) * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  rw [← stateSum_sumWord, ← eval₂_normalized_eq_stateSum, ← eval₂_normalized_eq_stateSum]
  exact congrArg _ (normalized_braidWord N)

end VolumeConjecture.Expansion.SevenThree

end
