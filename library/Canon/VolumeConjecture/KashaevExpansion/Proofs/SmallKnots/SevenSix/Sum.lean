/-
The values of the knot 7₆ as its reduced sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.OpenSum

/-!
# The values of the knot `7₆` as its reduced sum

The jumps at two labels `b`, `d` sum to a product and a sum in one index `a`.  Written in `q⁻¹`
by the reflection of the symbols, the terms are those of the data in `(a, b, d)`.

## Main results

* `VolumeConjecture.Expansion.SevenSix.sum_jumpTotal_eq`: the sum over the labels of the jumps.
* `VolumeConjecture.Expansion.SevenSix.kashaevValue_eq_sum`: the values.
-/

noncomputable section

open scoped Manifold ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenSix

variable {N : ℕ} [NeZero N]

/-- Conjugation at a complementary index. -/
theorem conj_qPochhammer_sub {n : ℕ} (hn : n < N) :
    conj (qPochhammer (root N) (N - 1 - n)) = N / qPochhammer (root N) n := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have h := Canon.Kashaev.qPochhammer_mul_inv hq.inv hn
  rw [inv_inv] at h
  rw [conj_qPochhammer_root, eq_div_iff (Canon.Kashaev.qPochhammer_ne_zero hq hn), h]

/-- The conjugate summand. -/
theorem conj_summand {a b d : ℕ} (hb : a + b < N) (hd : b + d < N) :
    conj (sumData.summand N ![(a : ℤ), b, d]) =
      (N : ℂ) ^ 3 * ((-1) ^ a * root N ^ (a + 1).choose 2 * qPochhammer (root N) (a + b) *
          qPochhammer (root N) (b + d)) /
        (root N ^ (b * d) * qPochhammer (root N) a ^ 3 * qPochhammer (root N) b ^ 3 *
          qPochhammer (root N) d ^ 2) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq hn
  have ha := hp a (by omega)
  have hb' := hp b (by omega)
  have hd' := hp d (by omega)
  have hqp : ∀ n : ℕ, root N ^ n ≠ 0 := fun n => pow_ne_zero n hq0
  have hs : ∀ n : ℕ, ((-1 : ℂ) ^ n) ≠ 0 := fun n => pow_ne_zero n (by norm_num)
  rw [summand_eq (NeZero.ne N) a b d (by omega) (by omega)]
  simp only [map_mul, map_div₀, map_pow, map_zpow₀, map_neg, map_one, conj_root,
    conj_qPochhammer_sub (show b < N by omega), conj_qPochhammer_sub (show d < N by omega)]
  simp only [conj_qPochhammer_root, Canon.Kashaev.qPochhammer_inv hq0, inv_zpow', neg_sub]
  rw [← Nat.cast_mul, zpow_sub₀ hq0, zpow_natCast, zpow_sub₀ hq0, zpow_natCast, zpow_natCast,
    choose_two_runs a b, choose_two_runs b d]
  simp only [pow_add]
  field_simp
  ring_nf
  simp only [mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

/-- **The sum over the labels of the jumps is the conjugate of the reduced sum.** -/
theorem sum_jumpTotal_eq :
    (N : ℂ) ^ 3 * ∑ b ∈ range N, ∑ d ∈ range (N - b),
        jumpTotal (root N) N b d / (qPochhammer (root N) b * qPochhammer (root N) d) =
      conj (∑ k ∈ sumData.indices N, sumData.summand N k) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  calc _ = ∑ b ∈ range N, ∑ d ∈ range (N - b), ∑ a ∈ range (N - b),
        conj (sumData.summand N ![(a : ℤ), b, d]) := by
        rw [mul_sum]
        refine sum_congr rfl fun b hb => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d hd => ?_
        rw [mem_range] at hb hd
        rw [jumpTotal_eq hq (by omega), mul_sum, sum_div, mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [mem_range] at ha
        rw [conj_summand (by omega) (by omega)]
        ring
    _ = _ := by
        rw [map_sum]
        simp only [sum_sigma']
        refine sum_nbij' (fun p => ![(p.2.2 : ℤ), p.1, p.2.1])
          (fun k => ⟨(k 1).toNat, (k 2).toNat, (k 0).toNat⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
        · rintro ⟨b, d, a⟩ hp
          simp only [mem_sigma, mem_range] at hp
          simp only [mem_indices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
        · intro k hk
          rw [mem_indices] at hk
          simp only [mem_sigma, mem_range]
          omega
        · rintro ⟨b, d, a⟩ _
          simp
        · intro k hk
          rw [mem_indices] at hk
          simp only [funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
            IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
          omega

/-- **The values of a closure of the word of `7₆`.** -/
theorem kashaevValue_eq_sum {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk tableWord)) L₀) :
    kashaevValue L₀.toSphere N = root N * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  have h6 : (-halfRoot N) ^ (6 : ℤ) = root N ^ (3 : ℤ) := by
    have h1 := root_zpow_eq_phaseFactor (N := N) 1
    simp only [phaseFactor, zpow_ofNat, pow_zero, pow_one, one_mul, mul_one] at h1
    rw [zpow_ofNat, zpow_ofNat, h1]
    ring
  rw [kashaevValue_eq_conj_openSum (n := 3) hw (Knot.Link.IsotopicB.refl _), openSum_tableWord,
    show ((3 : ℕ) : ℤ) - YangBaxter.wordExponent tableWord = 6 from rfl, h6,
    mul_comm ((N : ℂ) ^ 3) (root N ^ (-4 : ℤ)), mul_assoc, sum_jumpTotal_eq, ← mul_assoc,
    ← zpow_add₀ hq0, show (3 : ℤ) + -4 = -1 from rfl, _root_.zpow_neg_one, map_mul, map_inv₀,
    conj_root, inv_inv, Complex.conj_conj]

end VolumeConjecture.Expansion.SevenSix

end
