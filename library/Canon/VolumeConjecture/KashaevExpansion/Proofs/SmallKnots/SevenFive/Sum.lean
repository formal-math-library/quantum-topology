/-
The values of the knot 7₅ as its reduced sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Kernel

/-!
# The values of the knot `7₅` as its reduced sum

The word of `7₅` has twist regions of two and four positive crossings.  The first is one product,
the second the twist of the constant one.  The transformation of the sum of squares turns the jump
between them round and the finite identity of the kernel leaves the sum of the data.

## Main results

* `VolumeConjecture.Expansion.SevenFive.kashaevValue_eq_sum`: the values.
-/

noncomputable section

open scoped Manifold ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenFive

/-- The word has two twist regions. -/
theorem word_eq : word = twistShapeWord true true 2 4 := rfl

variable {N : ℕ} [NeZero N]

/-- Four positive crossings at the residue `0` are a twist. -/
theorem chainZero_true_four {s : ℕ} (hs : s < N) :
    chainZero N true 4 0 s =
      root N ^ (s + 4) * qPochhammer (root N) s * twistSum (root N) s := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  rw [chainZero_succ true 3 (by omega)]
  calc ∑ u ∈ range (s + 1), kashaevWeight N true 0 0 u * chainZero N true 3 (0 + u) (s - u)
      = ∑ u ∈ range (s + 1), ∑ i ∈ range (s + 1 - u), kashaevWeight N true 0 0 u *
          (kashaevWeight N true u 0 i * chainZero N true 2 (u + i) (s - (u + i))) := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [chainZero_succ true 2 (by omega), mul_sum,
          show s - u + 1 = s + 1 - u by omega, zero_add]
        exact sum_congr rfl fun i _ => by rw [Nat.sub_add_eq]
    _ = ∑ v ∈ range (s + 1), ∑ u ∈ range (v + 1), kashaevWeight N true 0 0 u *
          (kashaevWeight N true u 0 (v - u) *
            chainZero N true 2 (u + (v - u)) (s - (u + (v - u)))) :=
        (Finset.sum_range_diag_flip (s + 1) fun u i => kashaevWeight N true 0 0 u *
          (kashaevWeight N true u 0 i * chainZero N true 2 (u + i) (s - (u + i)))).symm
    _ = ∑ v ∈ range (s + 1), chainZero N true 2 0 v * chainZero N true 2 v (s - v) := by
        refine sum_congr rfl fun v hv => ?_
        rw [mem_range] at hv
        rw [chainZero_succ true 1 (show 0 + v < N by omega), sum_mul]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [zero_add, chainZero_one true (show u + (v - u) < N by omega),
          show u + (v - u) = v by omega]
        ring
    _ = _ := by
        rw [twistSum, mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [mem_range] at hv
        rw [chainZero_true_two (by omega), chainZero_true_two (by omega), zero_add,
          show v + (s - v) = s by omega, gaussian_eq_div hq (show v ≤ s by omega) hs,
          show qPochhammer (root N) 0 = 1 from rfl]
        have := Canon.Kashaev.qPochhammer_ne_zero hq (show v < N by omega)
        field_simp
        ring

/-- The jumps between the regions, turned round. -/
theorem sum_chainZero_true_two {C M : ℕ} (h : C + M < N) :
    ∑ j ∈ range (N - C - M), chainZero N true 2 C (M + j) *
        ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) =
      N * root N * ∑ i ∈ range (N - (C + M)), kernel (root N) (C + M) (C + i) C := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq hn
  set q := root N with hqdef
  set L := N - 1 - (C + M) with hL
  set s := C + M with hs
  clear_value s L
  have hA : ∀ j ∈ range (L + 1), chainZero N true 2 C (M + j) *
        ((-1) ^ M * q ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer q (M + j) / qPochhammer q j)) =
      N * ((-1) ^ M * q ^ (C + C ^ 2 + 1) / q ^ (M + 1).choose 2) *
          ((-1) ^ s * q ^ (s + 1).choose 2) * qPochhammer q s / qPochhammer q C ^ 2 *
        ((-1) ^ j * q ^ ((j + 1).choose 2 + C * j) *
          (∏ r ∈ range j, (1 - q ^ (s + C + 1) * (q ^ C)⁻¹ * q ^ r)) /
            (qPochhammer q j * qPochhammer q (L - j))) := by
    intro j hj
    rw [mem_range] at hj
    have hprod : qPochhammer q s * ∏ r ∈ range j, (1 - q ^ (s + C + 1) * (q ^ C)⁻¹ * q ^ r) =
        qPochhammer q (s + j) := by
      rw [show s + C + 1 = s + 1 + C by omega, pow_add q (s + 1) C,
        mul_inv_cancel_right₀ (pow_ne_zero C hq0), qPochhammer_mul_prod]
    have href := qPochhammer_reflect (show s + j < N by omega)
    rw [← hqdef, show N - 1 - (s + j) = L - j by omega] at href
    have he : q ^ (s + j + 2 + C ^ 2) *
        q ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) * q ^ (s + j + 1).choose 2 =
        q ^ (C + C ^ 2 + 1) / q ^ (M + 1).choose 2 * q ^ (s + 1).choose 2 *
          q ^ ((j + 1).choose 2 + C * j) := by
      rw [choose_two_runs, div_eq_mul_inv]
      simp only [← zpow_natCast q, ← zpow_neg, ← zpow_add₀ hq0]
      congr 1
      push_cast [hs]
      ring
    rw [chainZero_true_two (by omega), ← hqdef, show C + (M + j) = s + j by omega]
    have hu := mul_inv_cancel₀ (hp (M + j) (by omega))
    rw [pow_add (-1 : ℂ) s j, mul_comm (qPochhammer q (L - j)),
      ← eq_div_iff (hp (L - j) (by omega))] at href
    rw [← hprod] at href ⊢
    generalize ∏ r ∈ range j, (1 - q ^ (s + C + 1) * (q ^ C)⁻¹ * q ^ r) = P at href ⊢
    linear_combination (norm := ring) ((-1 : ℂ) ^ M * q ^ (s + j + 2 + C ^ 2) *
        q ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) * qPochhammer q s * P /
          (qPochhammer q C ^ 2 * qPochhammer q j)) * ((qPochhammer q s * P) * hu + href) +
      ((-1 : ℂ) ^ M * (-1) ^ s * (-1) ^ j * N * qPochhammer q s * P /
        (qPochhammer q C ^ 2 * qPochhammer q j * qPochhammer q (L - j))) * he
  have hB : ∀ i ∈ range (L + 1),
      N * ((-1) ^ M * q ^ (C + C ^ 2 + 1) / q ^ (M + 1).choose 2) *
          ((-1) ^ s * q ^ (s + 1).choose 2) * qPochhammer q s / qPochhammer q C ^ 2 *
        qPochhammer q (L + C) * (q ^ (i * i) * (q ^ (s + C + 1)) ^ i /
          (qPochhammer q i * qPochhammer q (i + C) * qPochhammer q (L - i))) =
      N * q * kernel q s (C + i) C := by
    intro i hi
    rw [mem_range] at hi
    have r1 := qPochhammer_reflect (show M < N by omega)
    rw [← hqdef, show N - 1 - M = L + C by omega] at r1
    have r2 := qPochhammer_reflect (show s + i < N by omega)
    rw [← hqdef, show N - 1 - (s + i) = L - i by omega] at r2
    have e1 : qPochhammer q (L + C) = N * ((-1) ^ M * q ^ (M + 1).choose 2) / qPochhammer q M := by
      rw [eq_div_iff (hp M (by omega)), r1]
    have e2 : qPochhammer q (s + i) =
        N * ((-1) ^ (s + i) * q ^ (s + i + 1).choose 2) / qPochhammer q (L - i) := by
      rw [eq_div_iff (hp _ (by omega)), ← r2, mul_comm]
    have he : q ^ (C + C ^ 2 + 1) * q ^ (s + 1).choose 2 * (q ^ (i * i) * (q ^ (s + C + 1)) ^ i) =
        q * q ^ ((C + i + 1).choose 2 + (C + 1).choose 2) * q ^ (s + i + 1).choose 2 := by
      rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have h1 := sq_add_self C
      have h2 := sq_add_self i
      have h3 := choose_two_runs C i
      have h4 := choose_two_runs s i
      linarith
    have hsM : ((-1 : ℂ) ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hsi : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [kernel, Nat.add_sub_cancel_left, add_comm i C,
      descSymbol_eq_div hq (show C ≤ s by omega) (by omega), show s - C = M by omega, e1, e2,
      pow_add (-1 : ℂ) s i]
    have hu := mul_inv_cancel₀ (pow_ne_zero ((M + 1).choose 2) hq0)
    linear_combination (norm := ring) (N ^ 2 * qPochhammer q s * (-1) ^ s /
      (qPochhammer q M * qPochhammer q C ^ 2 * qPochhammer q i * qPochhammer q (C + i) *
        qPochhammer q (L - i))) *
      (((-1 : ℂ) ^ M) ^ 2 * (q ^ (C + C ^ 2 + 1) * q ^ (s + 1).choose 2 *
          (q ^ (i * i) * (q ^ (s + C + 1)) ^ i)) * hu + ((-1 : ℂ) ^ M) ^ 2 * he +
        (q * q ^ ((C + i + 1).choose 2 + (C + 1).choose 2) * q ^ (s + i + 1).choose 2) * hsM -
        (q * q ^ ((C + i + 1).choose 2 + (C + 1).choose 2) * q ^ (s + i + 1).choose 2) * hsi)
  rw [show N - C - M = L + 1 by omega, show N - s = L + 1 by omega, sum_congr rfl hA, ← mul_sum,
    mul_sum (a := (N : ℂ) * q), ← sum_congr rfl hB, ← mul_sum,
    sum_sq_div_qPochhammer_eq hq (show L + C < N by omega)]
  rw [mul_assoc _ (qPochhammer q (L + C)), mul_div_cancel₀ _ (hp (L + C) (by omega))]

omit [NeZero N] in
/-- Pairs of sum below `N` by their sum. -/
theorem sum_pairs (G : ℕ → ℕ → ℂ) :
    ∑ C ∈ range N, ∑ M ∈ range (N - C), G C (C + M) =
      ∑ s ∈ range N, ∑ C ∈ range (s + 1), G C s := by
  refine ((sum_comm' (t' := range N) (s' := fun C => Ico C N)
    fun s C => by simp only [mem_range, mem_Ico]; omega).trans ?_).symm
  exact sum_congr rfl fun C _ => sum_Ico_eq_sum_range _ _ _

/-- The kernel over its whole range. -/
theorem sum_kernel_range {s : ℕ} (hs : s < N) :
    ∑ C ∈ range (s + 1), ∑ i ∈ range (N - s), kernel (root N) s (C + i) C =
      ∑ a ∈ range N, ∑ C ∈ range (a + 1), kernel (root N) s a C := by
  rw [← sum_pairs fun C a => kernel (root N) s a C]
  refine (sum_subset_zero_on_sdiff (range_subset_range.2 hs) (fun C hC => ?_) fun C hC => ?_)
  · simp only [mem_sdiff, mem_range] at hC
    exact sum_eq_zero fun i _ => by simp [kernel, descSymbol_eq_zero (show s < C by omega)]
  · rw [mem_range] at hC
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    simp [kernel, qPochhammer_eq_zero (isPrimitiveRoot_root (NeZero.ne N)) (NeZero.pos N)
      (show N ≤ s + i by omega)]

/-- The twist of one over all residues. -/
theorem qPochhammer_mul_twistSum {s : ℕ} (hs : s < N) :
    qPochhammer (root N) s * twistSum (root N) s =
      ∑ b ∈ range N, (-1) ^ b * root N ^ (b + 1).choose 2 *
        twistRoot (root N) (fun _ => 1) b * descSymbol (root N) s b := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  rw [← twistRoot_twistRoot_one hq hs, twistRoot, mul_sum]
  refine (sum_congr rfl fun b hb => ?_).trans
    (sum_subset (range_subset_range.2 hs) fun b _ hb => ?_)
  · rw [mem_range] at hb
    rw [descSymbol_eq_div hq (show b ≤ s by omega) hs]
    ring
  · rw [mem_range] at hb
    rw [descSymbol_eq_zero (show s < b by omega), mul_zero]

/-- The kernel and the transform of one give the summands of the data. -/
theorem sum_summand_eq {a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    N * ((-1) ^ b * root N ^ (b + 1).choose 2 * twistRoot (root N) (fun _ => 1) b *
        (root N ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) * qPochhammer (root N) b ^ 3 /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (b - a)))) =
      ∑ d ∈ range (b + 1), sumData.summand N ![(a : ℤ), b, d] := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  rw [twistRoot, ← sum_range_reflect]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [summand_eq (NeZero.ne N) a b d (by omega), Nat.add_sub_cancel,
    show b - (b - d) = d by omega]
  have href := qPochhammer_reflect (show d < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show a < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show b - a < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show d < N by omega)
  have hb' : (-1 : ℂ) ^ b * (-1) ^ (b - d) = (-1) ^ d := by
    rw [← pow_add, show b + (b - d) = d + 2 * (b - d) by omega, pow_add, pow_mul]
    simp
  have he : root N ^ (b + 1).choose 2 * root N ^ (b - d + 1).choose 2 *
      root N ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) =
      root N ^ (d + 1).choose 2 * root N ^ ((a : ℤ) ^ 2 - a * b - b * d - d) := by
    simp only [← zpow_natCast (root N), ← zpow_add₀ hq0]
    congr 1
    have h1 := choose_two_succ_mul_two b
    have h2 := choose_two_succ_mul_two (b - d)
    have h3 := choose_two_succ_mul_two d
    push_cast [Nat.cast_sub (show d ≤ b by omega)] at h1 h2 h3
    refine mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination h1 + h2 - h3
  have e : qPochhammer (root N) (N - 1 - d) =
      N * ((-1) ^ d * root N ^ (d + 1).choose 2) / qPochhammer (root N) d := by
    rw [eq_div_iff (Canon.Kashaev.qPochhammer_ne_zero hq (show d < N by omega)), href]
  rw [e, ← hb']
  linear_combination (norm := ring) (N * qPochhammer (root N) b ^ 3 * (-1) ^ b * (-1) ^ (b - d) /
    (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (b - a) * qPochhammer (root N) d)) * he

omit [NeZero N] in
/-- The sum of the data index by index. -/
theorem sum_indices_eq :
    ∑ k ∈ sumData.indices N, sumData.summand N k =
      ∑ b ∈ range N, ∑ a ∈ range (b + 1), ∑ d ∈ range (b + 1),
        sumData.summand N ![(a : ℤ), b, d] := by
  simp only [sum_sigma']
  refine (sum_nbij' (fun q : (_ : ℕ) × (_ : ℕ) × ℕ => ![(q.2.1 : ℤ), q.1, q.2.2])
    (fun k => ⟨(k 1).toNat, ⟨(k 0).toNat, (k 2).toNat⟩⟩) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨b, a, d⟩ hq
    simp only [mem_sigma, mem_range] at hq
    simp only [mem_indices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro k hk
    rw [mem_indices] at hk
    simp only [mem_sigma, mem_range]
    omega
  · rintro ⟨b, a, d⟩ _
    simp
  · intro k hk
    rw [mem_indices] at hk
    simp only [funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    omega
  · exact fun _ _ => rfl

/-- The sum of the word is the sum of the data up to a power of `q`. -/
theorem openSum_word :
    openSum (n := 2) N word =
      root N ^ 4 * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  calc openSum (n := 2) N word
      = ∑ C ∈ range N, ∑ M ∈ range (N - C), root N ^ ((C + M) + 4) *
          qPochhammer (root N) (C + M) * twistSum (root N) (C + M) *
            (N * root N * ∑ i ∈ range (N - (C + M)), kernel (root N) (C + M) (C + i) C) := by
        rw [word_eq, openSum_twistShapeWord]
        refine sum_congr rfl fun C hC => sum_congr rfl fun M hM => ?_
        rw [mem_range] at hC hM
        rw [chainZero_true_four (by omega), sum_chainZero_true_two (by omega)]
    _ = root N ^ 4 * (N * ∑ s ∈ range N, (qPochhammer (root N) s * twistSum (root N) s) *
          (root N ^ (s + 1) *
            ∑ a ∈ range N, ∑ C ∈ range (a + 1), kernel (root N) s a C)) := by
        rw [sum_pairs fun C s => root N ^ (s + 4) * qPochhammer (root N) s *
          twistSum (root N) s *
            (N * root N * ∑ i ∈ range (N - s), kernel (root N) s (C + i) C)]
        simp only [mul_sum (s := range N) (a := root N ^ 4),
          mul_sum (s := range N) (a := (N : ℂ))]
        refine sum_congr rfl fun s hs => ?_
        rw [mem_range] at hs
        rw [← mul_sum, ← mul_sum, sum_kernel_range hs]
        ring
    _ = root N ^ 4 * (N * ∑ b ∈ range N, (-1) ^ b * root N ^ (b + 1).choose 2 *
          twistRoot (root N) (fun _ => 1) b * ∑ a ∈ range N, ∑ C ∈ range (a + 1),
            ∑ s ∈ range N,
              root N ^ (s + 1) * descSymbol (root N) s b * kernel (root N) s a C) := by
        rw [sum_congr rfl fun s hs => by
          rw [qPochhammer_mul_twistSum (mem_range.1 hs), sum_mul], sum_comm]
        refine congrArg _ (congrArg _ (sum_congr rfl fun b _ => ?_))
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun C _ => by ring
    _ = _ := by
        rw [sum_indices_eq]
        refine congrArg _ ?_
        rw [mul_sum]
        refine sum_congr rfl fun b hb => ?_
        rw [mem_range] at hb
        rw [sum_congr rfl fun a ha => sum_kernel hq (mem_range.1 ha) hb, ← sum_filter,
          show (range N).filter (· ≤ b) = range (b + 1) by
            ext a; simp only [mem_filter, mem_range]; omega, mul_sum, mul_sum]
        exact sum_congr rfl fun a ha =>
          sum_summand_eq (Nat.lt_succ_iff.1 (mem_range.1 ha)) hb

/-- **The values of a closure of the word of `7₅`.** -/
theorem kashaevValue_eq_sum {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) L₀) :
    kashaevValue L₀.toSphere N =
      root N ^ (-2 : ℤ) * conj (∑ k ∈ sumData.indices N, sumData.summand N k) := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  have h4 : (-halfRoot N) ^ (-4 : ℤ) = root N ^ (-2 : ℤ) := by
    have h1 := root_zpow_eq_phaseFactor (N := N) 1
    simp only [phaseFactor, zpow_ofNat, pow_zero, pow_one, one_mul, mul_one] at h1
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_ofNat, zpow_ofNat, h1]
    ring
  rw [kashaevValue_eq_conj_openSum (n := 2) hw (Knot.Link.IsotopicB.refl _), openSum_word,
    show ((2 : ℕ) : ℤ) - YangBaxter.wordExponent word = -4 from rfl, h4, ← mul_assoc,
    ← zpow_natCast, ← zpow_add₀ hq0, show (-2 : ℤ) + ((4 : ℕ) : ℤ) = 2 from rfl, map_mul,
    map_zpow₀, conj_root, _root_.inv_zpow, _root_.zpow_neg]

end VolumeConjecture.Expansion.SevenFive

end
