/-
The values of the knot 6₂ as its reduced sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Data

/-!
# The values of the knot `6₂` as its reduced sum

The word of `6₂` has twist regions of one positive and three negative crossings.  The first sums
to one product by the q-binomial theorem and the second to a sum in one index.

## Main results

* `VolumeConjecture.Expansion.SixTwo.kashaevValue_eq_sum`: the values.
-/

noncomputable section

open scoped Manifold ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SixTwo

variable {N : ℕ} [NeZero N]

/-- The word has two twist regions. -/
theorem word_eq : word = twistShapeWord true false 1 3 := rfl

/-- Three negative crossings leave one index. -/
theorem chainZero_false_three {D : ℕ} (hD : D < N) :
    chainZero N false 3 0 D =
      ∑ v ∈ range (D + 1), N * root N ^ (-3 : ℤ) * (-1) ^ D *
        root N ^ (((D - v + 1).choose 2 : ℕ) - ((v + 1).choose 2 : ℕ) : ℤ) /
          (qPochhammer (root N) (D - v) * qPochhammer (root N) (N - 1 - D)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  rw [chainZero_succ false 2 (by omega)]
  calc ∑ u ∈ range (D + 1), kashaevWeight N false 0 0 u * chainZero N false 2 (0 + u) (D - u)
      = ∑ u ∈ range (D + 1), ∑ i ∈ range (D + 1 - u), kashaevWeight N false 0 0 u *
          (kashaevWeight N false u 0 i * chainZero N false 1 (u + i) (D - (u + i))) := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [chainZero_succ false 1 (by omega), mul_sum,
          show D - u + 1 = D + 1 - u by omega, zero_add]
        exact sum_congr rfl fun i _ => by rw [Nat.sub_add_eq]
    _ = ∑ v ∈ range (D + 1), ∑ u ∈ range (v + 1), kashaevWeight N false 0 0 u *
          (kashaevWeight N false u 0 (v - u) *
            chainZero N false 1 (u + (v - u)) (D - (u + (v - u)))) :=
        (Finset.sum_range_diag_flip (D + 1) fun u i => kashaevWeight N false 0 0 u *
          (kashaevWeight N false u 0 i * chainZero N false 1 (u + i) (D - (u + i)))).symm
    _ = ∑ v ∈ range (D + 1), chainZero N false 2 0 v * chainZero N false 1 v (D - v) := by
        refine sum_congr rfl fun v hv => ?_
        rw [mem_range] at hv
        rw [chainZero_succ false 1 (show 0 + v < N by omega), sum_mul]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [zero_add, chainZero_one false (show u + (v - u) < N by omega),
          show u + (v - u) = v by omega]
        ring
    _ = _ := by
        refine sum_congr rfl fun v hv => ?_
        rw [mem_range] at hv
        rw [chainZero_false_two (show v < N by omega), chainZero_one false (by omega),
          kashaevWeight, if_pos (by omega),
          show N - 1 - v - 0 - (D - v) = N - 1 - D by omega]
        have hr := qPochhammer_reflect (show v < N by omega)
        have h1 := Canon.Kashaev.qPochhammer_ne_zero hq (show v < N by omega)
        have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - v < N by omega)
        have h3 := Canon.Kashaev.qPochhammer_ne_zero hq (show D - v < N by omega)
        have h4 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - D < N by omega)
        have hS : (-1 : ℂ) ^ (D - v) = (-1) ^ D * (-1) ^ v := by
          rw [← pow_add, show D + v = D - v + 2 * v by omega, pow_add _ (D - v), pow_mul]
          simp
        simp only [crossingExponent, cond_false, Nat.cast_zero, sub_zero, zero_add, qPochhammer,
          prod_range_zero, mul_one, Nat.choose_succ_self, add_zero]
        simp only [qPochhammer] at hr h1 h2 h3 h4
        rw [zpow_add₀ hq0, zpow_natCast, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, hS,
          show (-3 : ℤ) = -2 + -1 from rfl, zpow_add₀ hq0]
        have hT : root N ^ (v + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
        have h2q : root N ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ hq0
        field_simp
        linear_combination -(N : ℂ) * hr

/-- The sum at the positive crossing and the jump next to it. -/
theorem sum_chainZero_true_one {C M : ℕ} (h : C + M < N) :
    ∑ j ∈ range (N - C - M), chainZero N true 1 C (M + j) *
        ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) =
      N * root N ^ (C * (C + M) + C) * qPochhammer (root N) (N - 1 - M) /
        (qPochhammer (root N) C ^ 2 * qPochhammer (root N) (N - 1 - C - M)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  set L := N - 1 - C - M with hL
  have hterm : ∀ j ∈ range (L + 1), chainZero N true 1 C (M + j) *
        ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) =
      N * root N ^ (C * (C + M) + C) / qPochhammer (root N) C *
        ((-1) ^ j * root N ^ j.choose 2 * (root N ^ (C + 1)) ^ j /
          (qPochhammer (root N) j * qPochhammer (root N) (L - j))) := by
    intro j hj
    rw [mem_range] at hj
    have hx : root N ^ (crossingExponent true C 0 (M + j : ℕ) + ((0 + 1).choose 2 : ℕ) +
          ((M + j + 1).choose 2 : ℕ)) *
        root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) =
        root N ^ (C * (C + M) + C) * (root N ^ j.choose 2 * (root N ^ (C + 1)) ^ j) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← zpow_natCast, ← zpow_add₀ hq0]
      congr 1
      simp only [crossingExponent, cond_true, zero_add, Nat.choose_succ_self]
      have hT : ∀ n : ℕ, (((n + 1).choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) :=
        choose_two_succ_mul_two
      have hj2 : ((j.choose 2 : ℕ) : ℤ) * 2 = (j : ℤ) * ((j : ℤ) - 1) := by
        rcases j with - | j
        · simp
        · rw [hT]; push_cast; ring
      push_cast
      have h1 := hT (M + j)
      have h2 := hT M
      push_cast at h1
      refine mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination h1 - h2 - hj2
    have hP := Canon.Kashaev.qPochhammer_ne_zero hq (show M + j < N by omega)
    have hS : ((-1 : ℂ) ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [chainZero_one true (by omega), kashaevWeight, if_pos (by omega),
      show N - 1 - C - 0 - (M + j) = L - j by omega, Nat.cast_zero, zero_add (M + j),
      show qPochhammer (root N) 0 = 1 from rfl, mul_one, pow_add (-1 : ℂ) M j]
    calc _ = N * (((-1 : ℂ) ^ M) ^ 2 * (-1) ^ j) *
          (root N ^ (crossingExponent true C 0 (M + j : ℕ) + ((0 + 1).choose 2 : ℕ) +
            ((M + j + 1).choose 2 : ℕ)) *
            root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ))) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) (M + j)) /
          (qPochhammer (root N) C * (qPochhammer (root N) j * qPochhammer (root N) (L - j))) := by
            ring
      _ = _ := by rw [hS, div_self hP, hx]; ring
  have hprod : (∏ r ∈ range L, (1 - root N ^ (C + 1) * root N ^ r)) *
      qPochhammer (root N) C = qPochhammer (root N) (N - 1 - M) := by
    rw [mul_comm, qPochhammer_mul_prod, show N - 1 - M = C + L by omega]
  have hC := Canon.Kashaev.qPochhammer_ne_zero hq (show C < N by omega)
  rw [show N - C - M = L + 1 by omega, sum_congr rfl hterm, ← mul_sum,
    sum_div_qPochhammer_eq_prod hq (by omega), ← hprod]
  field_simp

/-- The term of the state sum is the summand of the data. -/
theorem term_eq_summand {C M v : ℕ} (hM : C + M < N) (hv : v ≤ C + M) :
    N * root N ^ (-3 : ℤ) * (-1) ^ (C + M) *
        root N ^ (((C + M - v + 1).choose 2 : ℕ) - ((v + 1).choose 2 : ℕ) : ℤ) /
          (qPochhammer (root N) (C + M - v) * qPochhammer (root N) (N - 1 - (C + M))) *
      (N * root N ^ (C * (C + M) + C) * qPochhammer (root N) (N - 1 - M) /
        (qPochhammer (root N) C ^ 2 * qPochhammer (root N) (N - 1 - C - M))) =
      root N ^ (-3 : ℤ) *
        sumData.summand N ![(C : ℤ), (N - 1 - v : ℕ), (N - 1 - (C + M) : ℕ)] := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  rw [summand_eq (NeZero.ne N) C (N - 1 - v) (N - 1 - (C + M)) (by omega),
    show N - 1 - (N - 1 - (C + M)) = C + M by omega,
    show N - 1 - v - (N - 1 - (C + M)) = C + M - v by omega,
    show N - 1 - C - (N - 1 - (C + M)) = M by omega, show N - 1 - C - M = N - 1 - (C + M) by omega]
  have r1 := qPochhammer_reflect (show C < N by omega)
  have r2 := qPochhammer_reflect hM
  have r3 := qPochhammer_reflect (show M < N by omega)
  have h1 := Canon.Kashaev.qPochhammer_ne_zero hq (show C < N by omega)
  have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - (C + M) < N by omega)
  have h3 := Canon.Kashaev.qPochhammer_ne_zero hq (show M < N by omega)
  have h4 := Canon.Kashaev.qPochhammer_ne_zero hq (show C + M - v < N by omega)
  have key : root N ^ (((C + M - v + 1).choose 2 : ℕ) - ((v + 1).choose 2 : ℕ) : ℤ) *
      root N ^ (C * (C + M) + C) *
        (root N ^ (M + 1).choose 2 * root N ^ ((N - 1 - v + 1) * (N - 1 - (C + M)))) =
      root N ^ (C + 1).choose 2 *
        (root N ^ (C + M + 1).choose 2 * root N ^ (C + M + 1).choose 2) := by
    simp only [← zpow_natCast (root N), ← zpow_add₀ hq0]
    refine Canon.Kashaev.zpow_eq_zpow hq ⟨(N : ℤ) - 1 - v - (C + M : ℤ), ?_⟩
    have a1 := choose_two_succ_mul_two (C + M - v)
    have a2 := choose_two_succ_mul_two v
    have a3 := choose_two_succ_mul_two M
    have a4 := choose_two_succ_mul_two C
    have a5 := choose_two_succ_mul_two (C + M)
    have e1 : ((C + M - v : ℕ) : ℤ) = C + M - v := by omega
    have e2 : ((N - 1 - v : ℕ) : ℤ) = (N : ℤ) - 1 - v := by omega
    have e3 : ((N - 1 - (C + M) : ℕ) : ℤ) = (N : ℤ) - 1 - (C + M) := by omega
    rw [e1] at a1
    push_cast [e2, e3] at a1 a5 ⊢
    refine mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination a1 - a2 + a3 - a4 - 2 * a5
  have hs : ((-1 : ℂ) ^ C) * (-1) ^ M = (-1) ^ (C + M) := (pow_add _ _ _).symm
  have hS : ((-1 : ℂ) ^ (C + M)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  set PC := qPochhammer (root N) C
  set PC' := qPochhammer (root N) (N - 1 - C)
  set PD := qPochhammer (root N) (C + M)
  set PD' := qPochhammer (root N) (N - 1 - (C + M))
  set PM := qPochhammer (root N) M
  set PM' := qPochhammer (root N) (N - 1 - M)
  set X := root N ^ (((C + M - v + 1).choose 2 : ℕ) - ((v + 1).choose 2 : ℕ) : ℤ)
  set W := root N ^ (C * (C + M) + C)
  set V := root N ^ ((N - 1 - v + 1) * (N - 1 - (C + M)))
  have hV : V ≠ 0 := pow_ne_zero _ hq0
  have hTM : root N ^ (M + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
  have hsM : (-1 : ℂ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e1 : PC' = N * ((-1) ^ C * root N ^ (C + 1).choose 2) / PC := by
    rw [eq_div_iff h1, r1]
  have e2 : PD = N * ((-1) ^ (C + M) * root N ^ (C + M + 1).choose 2) / PD' := by
    rw [eq_div_iff h2, ← r2, mul_comm]
  have e3 : PM' = N * ((-1) ^ M * root N ^ (M + 1).choose 2) / PM := by
    rw [eq_div_iff h3, r3]
  have hC2 : ((-1 : ℂ) ^ C) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [e1, e2, e3, ← hs]
  field_simp
  linear_combination key - (root N ^ (C + 1).choose 2 * (root N ^ (C + M + 1).choose 2) ^ 2) *
    hC2

/-- The sum of the word is the sum of the data up to a power of `q`. -/
theorem openSum_word :
    openSum (n := 2) N word =
      root N ^ (-3 : ℤ) * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  rw [word_eq, openSum_twistShapeWord, mul_sum]
  have hin : ∀ C ∈ range N, ∀ M ∈ range (N - C), chainZero N false 3 0 (C + M) *
      ∑ j ∈ range (N - C - M), chainZero N true 1 C (M + j) *
        ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) =
      ∑ v ∈ range (C + M + 1), root N ^ (-3 : ℤ) *
        sumData.summand N ![(C : ℤ), (N - 1 - v : ℕ), (N - 1 - (C + M) : ℕ)] := by
    intro C hC M hM
    rw [mem_range] at hC hM
    rw [sum_chainZero_true_one (by omega), chainZero_false_three (by omega), sum_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    exact term_eq_summand (by omega) (by omega)
  rw [sum_congr rfl fun C hC => sum_congr rfl fun M hM => hin C hC M hM]
  simp only [sum_sigma']
  refine sum_nbij' (fun q => ![(q.1 : ℤ), (N - 1 - q.2.2 : ℕ), (N - 1 - (q.1 + q.2.1) : ℕ)])
    (fun k => ⟨(k 0).toNat, ⟨N - 1 - (k 2).toNat - (k 0).toNat, N - 1 - (k 1).toNat⟩⟩)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨C, M, v⟩ hq
    simp only [mem_sigma, mem_range] at hq
    simp only [mem_indices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro k hk
    rw [mem_indices] at hk
    simp only [mem_sigma, mem_range]
    omega
  · rintro ⟨C, M, v⟩ hq
    simp only [mem_sigma, mem_range] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.toNat_natCast]
    rw [show N - 1 - (N - 1 - (C + M)) - C = M by omega, show N - 1 - (N - 1 - v) = v by omega]
  · intro k hk
    rw [mem_indices] at hk
    simp only [funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    omega

/-- **The values of a closure of the word of `6₂`.** -/
theorem kashaevValue_eq_sum {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) L₀) :
    kashaevValue L₀.toSphere N =
      root N * conj (∑ k ∈ sumData.indices N, sumData.summand N k) := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  have h4 : (-halfRoot N) ^ (4 : ℤ) = root N ^ (2 : ℤ) := by
    have h1 := root_zpow_eq_phaseFactor (N := N) 1
    simp only [phaseFactor, zpow_ofNat, pow_zero, pow_one, one_mul, mul_one] at h1
    rw [zpow_ofNat, zpow_ofNat, h1]
    ring
  rw [kashaevValue_eq_conj_openSum (n := 2) hw (Knot.Link.IsotopicB.refl _), openSum_word,
    show ((2 : ℕ) : ℤ) - YangBaxter.wordExponent word = 4 from rfl, h4, ← mul_assoc,
    ← zpow_add₀ hq0, show (2 : ℤ) + -3 = -1 from rfl, _root_.zpow_neg_one, map_mul, map_inv₀,
    conj_root, inv_inv]

end VolumeConjecture.Expansion.SixTwo

end
