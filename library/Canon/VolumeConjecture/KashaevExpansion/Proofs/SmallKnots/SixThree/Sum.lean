/-
Kashaev's sum of the knot 6₃ as its reduced sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data

/-!
# The value of `6₃` is its reduced sum

The two twist regions of the word sum by the q-binomial theorem, and what is left is the reduced
sum divided by `q`.  For each `b` two more uses of the same identity turn the part of the reduced
sum at `b` into a sum that conjugation maps to itself, so the reduced sum is real.

## Main results

* `VolumeConjecture.Expansion.SixThree.openSum_eq`: the sum of the word.
* `VolumeConjecture.Expansion.SixThree.conj_sum_summand`: the reduced sum is real.
* `VolumeConjecture.Expansion.SixThree.kashaevValue_of_isClosure`: the value at a closure.
-/

noncomputable section

open scoped Manifold ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SixThree

variable {N : ℕ} [NeZero N]

/-- The q-binomial theorem at a power of `q`. -/
theorem sum_shift {c e : ℕ} (h : c + e < N) :
    ∑ a ∈ range (e + 1), (-1 : ℂ) ^ a * root N ^ ((a + 1).choose 2 + c * a) /
        (qPochhammer (root N) a * qPochhammer (root N) (e - a)) =
      qPochhammer (root N) (c + e) / (qPochhammer (root N) c * qPochhammer (root N) e) := by
  refine (sum_congr rfl fun a _ => ?_).trans (sum_div_qPochhammer_eq_quotient
    (isPrimitiveRoot_root (NeZero.ne N)) (show e < N by omega) (show c < N by omega))
  rw [Nat.choose_succ_succ' a, Nat.choose_one_right, ← pow_mul, mul_assoc _ (root N ^ a.choose 2),
    ← pow_add]
  congr 3
  ring

/-- Two positive crossings, with one symbol reflected. -/
theorem chainZero_true_two_eq {C J : ℕ} (h : C + J < N) :
    chainZero N true 2 C J =
      N * (-1) ^ (C + J) * root N ^ (2 + 2 * (C : ℤ) + J + 2 * C * C + C * J +
          ((J + 1).choose 2 : ℕ) - ((C + 1).choose 2 : ℕ)) * qPochhammer (root N) (C + J) /
        (qPochhammer (root N) C * qPochhammer (root N) C * qPochhammer (root N) J *
          qPochhammer (root N) (N - 1 - C - J)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have href := qPochhammer_reflect h
  rw [chainZero_true_two h, show (2 + 2 * (C : ℤ) + J + 2 * C * C + C * J +
      ((J + 1).choose 2 : ℕ) - ((C + 1).choose 2 : ℕ)) =
      ((C + J + 2 + C ^ 2 + (C + J + 1).choose 2 : ℕ) : ℤ) by
    rw [choose_two_runs]
    push_cast
    linarith [choose_two_succ_mul_two C], zpow_natCast, pow_add, Nat.sub_sub]
  have hp := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq hn
  have := hp C (by omega)
  have := hp J (by omega)
  have := hp (N - 1 - (C + J)) (by omega)
  field_simp
  linear_combination (root N ^ (C + J + 2 + C ^ 2) * qPochhammer (root N) (C + J)) * href

/-- The summand in whole powers of `q`. -/
theorem summand_eq_zpow {a b c : ℕ} (hc : a + c < N) :
    sumData.summand N ![(a : ℤ), b, c] =
      qPochhammer (root N) (N - 1 - a) * qPochhammer (root N) (N - 1 - b) ^ 2 /
          (qPochhammer (root N) a * qPochhammer (root N) c * qPochhammer (root N) (c - b)) *
        ((-1) ^ c * root N ^ ((((c + 1).choose 2 : ℕ) : ℤ) - a * b - b * c - b)) := by
  rw [summand_eq (NeZero.ne N) a b c hc, root, ← Complex.exp_int_mul]
  congr 3
  have h : (((c + 1).choose 2 : ℕ) : ℂ) * 2 = c * (c + 1) := by
    exact_mod_cast choose_two_succ_mul_two c
  push_cast
  linear_combination -(Real.pi * Complex.I / N) * h

omit [NeZero N] in
/-- The sum over the range in the indices `b`, `a` and `c - b`. -/
theorem sum_indices_eq (f : (Fin 3 → ℤ) → ℂ) :
    ∑ k ∈ sumData.indices N, f k =
      ∑ b ∈ range N, ∑ a ∈ range (N - b), ∑ s ∈ range (N - b - a),
        f ![(a : ℤ), b, (b + s : ℕ)] := by
  simp only [sum_sigma']
  refine sum_nbij' (fun k => ⟨(k 1).toNat, ⟨(k 0).toNat, (k 2 - k 1).toNat⟩⟩)
    (fun x => ![(x.2.1 : ℤ), x.1, (x.1 + x.2.2 : ℕ)]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_indices] at hk
    simp only [mem_sigma, mem_range]
    omega
  · rintro ⟨b, a, s⟩ hx
    simp only [mem_sigma, mem_range] at hx
    rw [mem_indices]
    simp
    omega
  · intro k hk
    rw [mem_indices] at hk
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨b, a, s⟩ -
    simp
  · intro k hk
    rw [mem_indices] at hk
    congr 1
    funext i
    fin_cases i <;> simp <;> omega

/-- A term of the sum of the word is a summand divided by `q`. -/
theorem twistTerm_eq {a b s : ℕ} (h : a + b + s < N) :
    chainZero N false 2 0 (a + (N - 1 - a - b - s)) *
        (chainZero N true 2 a (N - 1 - a - b - s + s) *
          ((-1) ^ (N - 1 - a - b - s) *
            root N ^ (-((1 + ((N - 1 - a - b - s : ℕ) : ℤ)) * (1 + s)) -
              ((N - 1 - a - b - s + 1).choose 2 : ℕ)) *
            (qPochhammer (root N) (N - 1 - a - b - s + s) / qPochhammer (root N) s))) =
      root N ^ (-1 : ℤ) * sumData.summand N ![(a : ℤ), b, (b + s : ℕ)] := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨M, hN⟩ : ∃ M, N = a + b + s + M + 1 := ⟨N - 1 - a - b - s, by omega⟩
  rw [show N - 1 - a - b - s = M by omega, chainZero_false_two (by omega),
    chainZero_true_two_eq (by omega), summand_eq_zpow (by omega),
    show N - 1 - (a + M) = b + s by omega, show N - 1 - a - (M + s) = b by omega,
    show b + s - b = s by omega, show N - 1 - b = a + (M + s) by omega]
  have ha := qPochhammer_reflect (show a < N by omega)
  have hb := qPochhammer_reflect (show b < N by omega)
  rw [show N - 1 - b = a + (M + s) by omega] at hb
  have hz : root N ^ (2 + 2 * (a : ℤ) + (M + s : ℕ) + 2 * a * a +
        a * (M + s : ℕ) + ((M + s + 1).choose 2 : ℕ) - ((a + 1).choose 2 : ℕ)) *
      root N ^ (-((1 + (M : ℤ)) * (1 + s)) - ((M + 1).choose 2 : ℕ)) =
      root N ^ (1 : ℤ) * root N ^ (a + 1).choose 2 * root N ^ (b + 1).choose 2 *
        root N ^ ((((b + s + 1).choose 2 : ℕ) : ℤ) - a * b - b * (b + s : ℕ) - b) := by
    rw [← zpow_natCast _ ((a + 1).choose 2), ← zpow_natCast _ ((b + 1).choose 2)]
    simp only [← zpow_add₀ hq0]
    refine Canon.Kashaev.zpow_eq_zpow hq ⟨(a : ℤ), ?_⟩
    rw [show (N : ℤ) = a + b + s + M + 1 by omega]
    push_cast
    rw [choose_two_runs M s, choose_two_runs b s]
    push_cast
    nlinarith [choose_two_succ_mul_two a,
      choose_two_succ_mul_two b, choose_two_succ_mul_two s]
  have hS : (-1 : ℂ) ^ M * (-1) ^ M = 1 := by rw [← mul_pow]; simp
  have hS' : (-1 : ℂ) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show a < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show b < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show s < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show b + s < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show M + s < N by omega)
  rw [← eq_div_iff (by assumption)] at ha hb
  rw [ha, sq, mul_comm (qPochhammer (root N) (a + (M + s))) (qPochhammer (root N) (a + (M + s)))]
  nth_rewrite 2 [hb]
  simp only [pow_add (-1 : ℂ)]
  field_simp
  rw [zpow_one] at hz
  rw [sq ((-1 : ℂ) ^ M), sq ((-1 : ℂ) ^ b), hS, hS']
  linear_combination ((N : ℂ) ^ 2 * qPochhammer (root N) (a + (M + s))) * hz

/-- **The sum of the word** is the reduced sum divided by `q`. -/
theorem openSum_eq :
    openSum (n := 2) N braidWord =
      root N ^ (-1 : ℤ) * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  rw [show braidWord = twistShapeWord true false 2 2 from rfl, openSum_twistShapeWord,
    sum_indices_eq, mul_sum]
  simp only [mul_sum, sum_sigma']
  refine sum_nbij' (fun x => ⟨N - 1 - x.1 - x.2.1 - x.2.2, ⟨x.1, x.2.2⟩⟩)
    (fun y => ⟨y.2.1, ⟨N - 1 - y.2.1 - y.1 - y.2.2, y.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, M, j⟩ hx
    simp only [mem_sigma, mem_range] at hx ⊢
    omega
  · rintro ⟨b, a, s⟩ hy
    simp only [mem_sigma, mem_range] at hy ⊢
    omega
  · rintro ⟨C, M, j⟩ hx
    simp only [mem_sigma, mem_range] at hx
    simp only [show N - 1 - C - (N - 1 - C - M - j) - j = M by omega]
  · rintro ⟨b, a, s⟩ hy
    simp only [mem_sigma, mem_range] at hy
    simp only [show N - 1 - a - (N - 1 - a - b - s) - s = b by omega]
  · rintro ⟨C, M, j⟩ hx
    simp only [mem_sigma, mem_range] at hx
    have h := twistTerm_eq (N := N) (a := C) (b := N - 1 - C - M - j) (s := j) (by omega)
    rwa [show N - 1 - C - (N - 1 - C - M - j) - j = M by omega] at h

/-- The conjugate of a summand at the indices `a`, `b` and `b + s`, without its factor at `b`. -/
def realTerm (N b a s : ℕ) : ℂ :=
  (-1) ^ a * root N ^ ((a + 1).choose 2 + b * a) * qPochhammer (root N) (N - 1 - b - s) /
    (qPochhammer (root N) a * qPochhammer (root N) a * qPochhammer (root N) s)

/-- A term that conjugation and a reflection of `k` map to itself. -/
def symmTerm (N b t k : ℕ) : ℂ :=
  (N : ℂ) ^ 2 / (qPochhammer (root N) t * qPochhammer (root N)⁻¹ t *
    (qPochhammer (root N)⁻¹ k * qPochhammer (root N) (b + k) *
      (qPochhammer (root N) (N - 1 - b - t - k) *
        qPochhammer (root N)⁻¹ (N - 1 - t - k))))

/-- The conjugate of a summand. -/
theorem conj_summand {a b s : ℕ} (h : a + b + s < N) :
    conj (sumData.summand N ![(a : ℤ), b, (b + s : ℕ)]) =
      (N : ℂ) ^ 2 / (qPochhammer (root N) b * qPochhammer (root N)⁻¹ b) *
        realTerm N b a s := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  rw [summand_eq_zpow (by omega), Nat.add_sub_cancel_left]
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_zpow₀, conj_root,
    conj_qPochhammer_root, realTerm, inv_zpow']
  have hz : root N ^ (-((((b + s + 1).choose 2 : ℕ) : ℤ) - a * b - b * (b + s : ℕ) - b)) *
      root N ^ (s + 1).choose 2 =
      root N ^ (b + 1).choose 2 * root N ^ (b * a) := by
    rw [← zpow_natCast _ ((s + 1).choose 2), ← zpow_natCast _ ((b + 1).choose 2),
      ← zpow_natCast _ (b * a), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    push_cast
    rw [choose_two_runs b s]
    push_cast
    nlinarith [choose_two_succ_mul_two b]
  have hA := Canon.Kashaev.qPochhammer_mul_inv hq.inv (show a < N by omega)
  have hB := Canon.Kashaev.qPochhammer_mul_inv hq.inv (show b < N by omega)
  have hC := Canon.Kashaev.qPochhammer_mul_inv hq (show b + s < N by omega)
  rw [inv_inv] at hA hB
  rw [← Nat.sub_sub (N - 1) b s] at hC
  have hp : ∀ n < N, qPochhammer (root N) n ≠ 0 :=
    fun n => Canon.Kashaev.qPochhammer_ne_zero hq
  have hp' : ∀ n < N, qPochhammer (root N)⁻¹ n ≠ 0 :=
    fun n => Canon.Kashaev.qPochhammer_ne_zero hq.inv
  rw [← eq_div_iff (hp _ (by omega))] at hA hB
  rw [← eq_div_iff (hp' _ (by omega))] at hC
  rw [hA, hB, hC]
  simp only [Canon.Kashaev.qPochhammer_inv hq0, pow_add]
  have := hp a (by omega)
  have := hp b (by omega)
  have := hp s (by omega)
  have := hp (b + s) (by omega)
  have hS : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  field_simp
  rw [hS, hS]
  linear_combination ((N : ℂ) ^ 3) * hz

/-- The part at `b` in the variables that conjugation permutes. -/
theorem sum_realTerm_eq {b : ℕ} (hb : b < N) :
    ∑ a ∈ range (N - b), ∑ s ∈ range (N - b - a), realTerm N b a s =
      ∑ t ∈ range (N - b), ∑ k ∈ range (N - b - t), symmTerm N b t k := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp : ∀ n < N, qPochhammer (root N) n ≠ 0 :=
    fun n => Canon.Kashaev.qPochhammer_ne_zero hq
  set mid : ℕ → ℕ → ℕ → ℕ → ℂ := fun a k t w =>
    (-1) ^ a * root N ^ ((a + 1).choose 2 + (b + k) * a) * ((-1) ^ k *
      root N ^ (k + 1).choose 2) * qPochhammer (root N) (k + t) /
      (qPochhammer (root N) a * qPochhammer (root N) k * qPochhammer (root N) t *
        qPochhammer (root N) w) with hmid
  have hl : ∀ a ∈ range (N - b), ∀ s ∈ range (N - b - a), realTerm N b a s =
      ∑ k ∈ range (N - 1 - b - a - s + 1), mid a k (N - 1 - b - a - s - k) s := by
    intro a ha s hs
    rw [mem_range] at ha hs
    set r := N - 1 - b - a - s with hr
    rw [realTerm, show N - 1 - b - s = a + r by omega]
    have he := sum_shift (N := N) (c := a) (e := r) (by omega)
    rw [eq_div_iff (mul_ne_zero (hp _ (by omega)) (hp _ (by omega)))] at he
    rw [← he, sum_mul, mul_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    simp only [hmid]
    rw [show k + (r - k) = r by omega, add_mul, ← add_assoc ((a + 1).choose 2),
      pow_add, pow_add, pow_add, mul_comm a k]
    have := hp a (by omega)
    field_simp
    ring
  have hr : ∀ t ∈ range (N - b), ∀ k ∈ range (N - b - t), symmTerm N b t k =
      ∑ a ∈ range (N - 1 - b - t - k + 1), mid a k t (N - 1 - b - t - k - a) := by
    intro t ht k hk
    rw [mem_range] at ht hk
    set e := N - 1 - b - t - k with he
    have hshift := sum_shift (N := N) (c := b + k) (e := e) (by omega)
    simp only [hmid]
    rw [sum_congr rfl fun a _ => show _ = (-1) ^ k * root N ^ (k + 1).choose 2 *
        qPochhammer (root N) (k + t) / (qPochhammer (root N) k * qPochhammer (root N) t) *
        ((-1) ^ a * root N ^ ((a + 1).choose 2 + (b + k) * a) /
          (qPochhammer (root N) a * qPochhammer (root N) (e - a))) by ring,
      ← mul_sum, hshift, symmTerm]
    have hA := Canon.Kashaev.qPochhammer_mul_inv hq (show t < N by omega)
    have hB := Canon.Kashaev.qPochhammer_mul_inv hq (show N - 1 - (k + t) < N by omega)
    rw [show N - 1 - (N - 1 - (k + t)) = k + t by omega] at hB
    rw [show b + k + e = N - 1 - t by omega, show N - 1 - t - k = N - 1 - (k + t) by omega]
    have hp' : ∀ n < N, qPochhammer (root N)⁻¹ n ≠ 0 :=
      fun n => Canon.Kashaev.qPochhammer_ne_zero hq.inv
    rw [← eq_div_iff (hp' _ (by omega))] at hA hB
    rw [hA, hB, Canon.Kashaev.qPochhammer_inv (hq.ne_zero (NeZero.ne N)) k]
    have := hp k (by omega)
    have := hp t (by omega)
    have := hp (b + k) (by omega)
    have := hp e (by omega)
    have := hp' t (by omega)
    have := hp' (N - 1 - (k + t)) (by omega)
    have : root N ≠ 0 := Complex.exp_ne_zero _
    have hS : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [← he]
    field_simp
    rw [hS, mul_one]
  rw [sum_congr rfl fun a ha => sum_congr rfl (hl a ha),
    sum_congr rfl fun t ht => sum_congr rfl (hr t ht)]
  simp only [sum_sigma']
  refine sum_nbij' (fun x => ⟨N - 1 - b - x.1 - x.2.1 - x.2.2, ⟨x.2.2, x.1⟩⟩)
    (fun y => ⟨y.2.2, ⟨N - 1 - b - y.1 - y.2.1 - y.2.2, y.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, s, k⟩ hx
    simp only [mem_sigma, mem_range] at hx ⊢
    omega
  · rintro ⟨t, k, a⟩ hy
    simp only [mem_sigma, mem_range] at hy ⊢
    omega
  · rintro ⟨a, s, k⟩ hx
    simp only [mem_sigma, mem_range] at hx
    simp only [show N - 1 - b - (N - 1 - b - a - s - k) - k - a = s by omega]
  · rintro ⟨t, k, a⟩ hy
    simp only [mem_sigma, mem_range] at hy
    simp only [show N - 1 - b - a - (N - 1 - b - t - k - a) - k = t by omega]
  · rintro ⟨a, s, k⟩ hx
    simp only [mem_sigma, mem_range] at hx
    simp only [show N - 1 - b - (N - 1 - b - a - s - k) - k - a = s by omega]

/-- **The reduced sum is real.** -/
theorem conj_sum_summand :
    conj (∑ k ∈ sumData.indices N, sumData.summand N k) =
      ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have key : conj (∑ k ∈ sumData.indices N, sumData.summand N k) =
      ∑ b ∈ range N, (N : ℂ) ^ 2 / (qPochhammer (root N) b * qPochhammer (root N)⁻¹ b) *
        ∑ t ∈ range (N - b), ∑ k ∈ range (N - b - t), symmTerm N b t k := by
    rw [sum_indices_eq]
    simp only [map_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_realTerm_eq (mem_range.1 hb)]
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun s hs => ?_
    rw [mem_range] at hb ha hs
    exact conj_summand (by omega)
  have hfix : conj (conj (∑ k ∈ sumData.indices N, sumData.summand N k)) =
      conj (∑ k ∈ sumData.indices N, sumData.summand N k) := by
    rw [key, map_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [map_mul, map_div₀, map_pow, map_natCast, conj_qPochhammer_root,
      conj_qPochhammer_inv_root, mul_comm (qPochhammer (root N)⁻¹ b), map_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at ht hk
    simp only [symmTerm, map_mul, map_div₀, map_pow, map_natCast, conj_qPochhammer_root,
      conj_qPochhammer_inv_root]
    rw [show N - 1 - b - t - (N - b - t - 1 - k) = k by omega,
      show N - 1 - t - (N - b - t - 1 - k) = b + k by omega,
      show b + (N - b - t - 1 - k) = N - 1 - t - k by omega,
      show N - b - t - 1 - k = N - 1 - b - t - k by omega]
    ring
  rw [Complex.conj_conj] at hfix
  exact hfix.symm

/-- **The Kashaev invariants of a closure of the word** are the reduced sums. -/
theorem kashaevValue_of_isClosure {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk braidWord)) L₀) :
    kashaevValue L₀.toSphere N = ∑ k ∈ sumData.indices N, sumData.summand N k := by
  rw [kashaevValue_eq_conj_openSum (n := 2) hw (Knot.Link.IsotopicB.refl _), openSum_eq,
    ← mul_assoc]
  have h : (-halfRoot N) ^ (((2 : ℕ) : ℤ) - YangBaxter.wordExponent braidWord) *
      root N ^ (-1 : ℤ) = 1 := by
    rw [show YangBaxter.wordExponent braidWord = 0 by decide, sub_zero, zpow_natCast, neg_sq,
      halfRoot, root, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
      ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [h, one_mul, conj_sum_summand]

end VolumeConjecture.Expansion.SixThree

end
