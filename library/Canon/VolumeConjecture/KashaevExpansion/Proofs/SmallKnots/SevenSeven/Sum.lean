/-
The values of the knot 7₇ as its reduced sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Kernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.PathSum

/-!
# The values of the knot `7₇` as its reduced sum

The crossings of the word leave four residues and three inner sums.  The inner sums are q-binomial
sums, and so are the changes of the residues that follow; at the end the word and the data agree
slice by slice in two residues.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.kashaevValue_eq_sum`: the values.
-/

noncomputable section

open scoped Manifold ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenSeven

variable {N : ℕ} [NeZero N]

/-- A symbol times a sum over all residues is a partial sum of reciprocals. -/
theorem qPochhammer_mul_sum_residues {m : ℕ} (hm : m < N) :
    qPochhammer (root N) (N - 1 - m) * ∑ a ∈ range N, (-1) ^ a * root N ^ (a + 1).choose 2 *
        (root N ^ (N - 1 - m)) ^ a / qPochhammer (root N) a =
      ∑ C ∈ range (m + 1),
        (-1) ^ C * root N ^ (C + 1).choose 2 / qPochhammer (root N) C := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  set S : ℕ → ℂ := fun D => ∑ a ∈ range (M + 1), (-1) ^ a * root (M + 1) ^ (a + 1).choose 2 *
    (root (M + 1) ^ D) ^ a / qPochhammer (root (M + 1)) a with hS
  have hN : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)
  have r0 := qPochhammer_reflect (N := M + 1) (n := 0) (Nat.succ_pos M)
  have r1 := qPochhammer_reflect (N := M + 1) (n := M) (Nat.lt_succ_self M)
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self,
    show qPochhammer (root (M + 1)) 0 = 1 from rfl, pow_zero, mul_one, one_mul, zero_add,
    Nat.choose_succ_self] at r0 r1
  have hsign : (-1 : ℂ) ^ M * root (M + 1) ^ (M + 1).choose 2 = 1 :=
    mul_left_cancel₀ hN (by linear_combination r0 - r1)
  have hstep : ∀ D, S D = (1 - root (M + 1) ^ (D + 1)) * S (D + 1) + 1 / ((M + 1 : ℕ) : ℂ) := by
    intro D
    have hd : S D - S (D + 1) = -(root (M + 1) ^ (D + 1)) * ∑ a ∈ range M, (-1) ^ a *
        root (M + 1) ^ (a + 1).choose 2 * (root (M + 1) ^ (D + 1)) ^ a /
          qPochhammer (root (M + 1)) a := by
      rw [hS, ← sum_sub_distrib, sum_range_succ', mul_sum]
      simp only [pow_zero, sub_self, add_zero]
      refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      have := hp a (by omega)
      have : 1 - root (M + 1) ^ (a + 1) ≠ 0 := right_ne_zero_of_mul
        (Canon.Kashaev.qPochhammer_succ (root (M + 1)) a ▸ hp (a + 1) (by omega))
      rw [Canon.Kashaev.qPochhammer_succ, choose_two_succ (a + 1), pow_add _ ((a + 1).choose 2),
        pow_succ (-1 : ℂ)]
      generalize hv : 1 - root (M + 1) ^ (a + 1) = v at this ⊢
      field_simp
      subst hv
      ring
    have he : root (M + 1) ^ (D + 1) * (root (M + 1) ^ (D + 1)) ^ M = 1 := by
      rw [← pow_succ', ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
    have hlast : S (D + 1) = ∑ a ∈ range M, (-1) ^ a *
        root (M + 1) ^ (a + 1).choose 2 * (root (M + 1) ^ (D + 1)) ^ a /
          qPochhammer (root (M + 1)) a +
            (root (M + 1) ^ (D + 1)) ^ M / ((M + 1 : ℕ) : ℂ) := by
      simp only [hS]
      rw [sum_range_succ, hsign, r0, one_mul]
    linear_combination (norm := ring) hd + root (M + 1) ^ (D + 1) * hlast +
      (1 / ((M + 1 : ℕ) : ℂ)) * he
  induction m with
  | zero =>
    simp only [Nat.add_sub_cancel, Nat.sub_zero, zero_add, sum_range_one, pow_zero,
      Nat.choose_succ_self, mul_one, show qPochhammer (root (M + 1)) 0 = 1 from rfl, div_one]
    change qPochhammer (root (M + 1)) M * S M = 1
    rw [hstep, hq.pow_eq_one, sub_self, zero_mul, zero_add, r0]
    field_simp
  | succ m ih =>
    have hr := qPochhammer_reflect (N := M + 1) (show m + 1 < M + 1 from hm)
    rw [Nat.add_sub_cancel] at hr
    have h' := ih (by omega)
    rw [Nat.add_sub_cancel, show M - m = M - (m + 1) + 1 by omega,
      Canon.Kashaev.qPochhammer_succ] at h'
    rw [sum_range_succ _ (m + 1), Nat.add_sub_cancel]
    change qPochhammer (root (M + 1)) (M - (m + 1)) * S (M - (m + 1)) = _
    have h'' := eq_div_iff (hp (m + 1) hm) |>.2 hr
    rw [hstep]
    linear_combination (norm := (field_simp; ring)) h' + (1 / ((M + 1 : ℕ) : ℂ)) * h''

/-- The last positive crossing summed over its residue and jump. -/
theorem positiveSum_eq {D : ℕ} (hD : D < N) :
    positiveSum N D =
      N * root N ^ (D + 1) * ∑ a ∈ range N, (-1) ^ a * root N ^ (a + 1).choose 2 *
        (root N ^ D) ^ a / qPochhammer (root N) a := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  have hm := qPochhammer_mul_sum_residues (N := N) (m := N - 1 - D) (by omega)
  rw [show N - 1 - (N - 1 - D) = D by omega, mul_comm, ← eq_div_iff (hp D hD)] at hm
  rw [positiveSum, hm, ← sum_subset (s₁ := range (N - 1 - D + 1)) (range_subset_range.2 (by omega))
    fun C _ hC => sum_eq_zero fun B _ => kashaevWeight_eq_zero (by
      rw [mem_range] at hC; omega), sum_div, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [mem_range] at hC
  rw [← sum_subset (s₁ := range (N - 1 - C - D + 1)) (range_subset_range.2 (by omega))
    fun B _ hB => kashaevWeight_eq_zero (by rw [mem_range] at hB; omega)]
  have hterm : ∀ B ∈ range (N - 1 - C - D + 1), kashaevWeight N true C B D =
      N * (-1) ^ D * root N ^ (1 + C + D + C * (C + D) + (D + 1).choose 2) /
          (qPochhammer (root N) C * qPochhammer (root N) D) *
        ((-1) ^ B * root N ^ B.choose 2 * (root N ^ (C + D + 1)) ^ B /
          (qPochhammer (root N) B * qPochhammer (root N) (N - 1 - C - D - B))) := by
    intro B hB
    rw [mem_range] at hB
    have he : root N ^ (crossingExponent true C B D + ((B + 1).choose 2 : ℕ) +
        ((D + 1).choose 2 : ℕ)) = root N ^ (1 + C + D + C * (C + D) + (D + 1).choose 2) *
          (root N ^ B.choose 2 * (root N ^ (C + D + 1)) ^ B) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← zpow_natCast]
      congr 1
      simp only [crossingExponent, cond_true, choose_two_succ B]
      push_cast
      ring
    rw [kashaevWeight, if_pos (by omega), he, Nat.sub_right_comm (N - 1 - C) D B,
      pow_add (-1 : ℂ)]
    ring
  have hprod : qPochhammer (root N) (C + D) *
      ∏ r ∈ range (N - 1 - C - D), (1 - root N ^ (C + D + 1) * root N ^ r) = N := by
    have h0 := qPochhammer_reflect (N := N) (n := 0) (NeZero.pos N)
    simp only [show qPochhammer (root N) 0 = 1 from rfl, mul_one, Nat.sub_zero, pow_zero, zero_add,
      Nat.choose_succ_self] at h0
    rw [show N - 1 = C + D + (N - 1 - C - D) by omega] at h0
    rw [← h0, qPochhammer_mul_prod]
  rw [sum_congr rfl hterm, ← mul_sum, sum_div_qPochhammer_eq_prod hq (by omega)]
  generalize ∏ r ∈ range (N - 1 - C - D), (1 - root N ^ (C + D + 1) * root N ^ r) = Q at hprod ⊢
  have hr := qPochhammer_reflect (show C + D < N by omega)
  rw [show N - 1 - (C + D) = N - 1 - C - D by omega] at hr
  have hx : root N ^ (C + D + 1).choose 2 * root N ^ (D + 1) * root N ^ (C + 1).choose 2 =
      root N ^ (1 + C + D + C * (C + D) + (D + 1).choose 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    rw [choose_two_runs]
    have := sq_add_self C
    linarith
  have hS : ((-1 : ℂ) ^ C) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have := hp C (by omega)
  have := hp D hD
  have := hp (C + D) (by omega)
  have := hp (N - 1 - C - D) (by omega)
  have e1 : Q = N / qPochhammer (root N) (C + D) := by
    rw [eq_div_iff (hp (C + D) (by omega)), mul_comm, hprod]
  have e2 : qPochhammer (root N) (N - 1 - C - D) =
      N * ((-1) ^ (C + D) * root N ^ (C + D + 1).choose 2) /
        qPochhammer (root N) (C + D) := by
    rw [eq_div_iff (hp (C + D) (by omega)), hr]
  have := pow_ne_zero ((C + D + 1).choose 2) hq0
  rw [e1, e2, ← hx, pow_add (-1 : ℂ)]
  field_simp
  rw [hS]

/-- The two negative crossings without the sums. -/
theorem kashaevWeight_false_mul {C B r k l : ℕ} (h : C + B + r + k < N) (hl : l ≤ r) :
    kashaevWeight N false C B (r + k) * kashaevWeight N false k l (N - 1 - (r + k)) =
      (-1) ^ C * root N ^ ((B.choose 2 : ℤ) - 2 - (C + B + 1).choose 2 - (C + B) * r) /
          (qPochhammer (root N) C * qPochhammer (root N) B) *
        (((root N ^ (C + B))⁻¹) ^ k *
          (qPochhammer (root N) (C + B + r + k) / qPochhammer (root N) k)) *
        ((-1) ^ l * root N ^ l.choose 2 /
          (qPochhammer (root N) l * qPochhammer (root N) (r - l))) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set E := N - 1 - (r + k) with hE
  have r1 := qPochhammer_reflect h
  have r2 := qPochhammer_reflect (show E < N by omega)
  rw [show N - 1 - E = r + k by omega] at r2
  have e1 : qPochhammer (root N) (N - 1 - (C + B + r + k)) =
      N * ((-1) ^ (C + B + r + k) * root N ^ (C + B + r + k + 1).choose 2) /
        qPochhammer (root N) (C + B + r + k) := by rw [eq_div_iff (hp _ h), r1]
  have e2 : qPochhammer (root N) E = N * ((-1) ^ E * root N ^ (E + 1).choose 2) /
      qPochhammer (root N) (r + k) := by
    rw [eq_div_iff (hp _ (by omega)), mul_comm, r2]
  have h1 : root N ^ (crossingExponent false C B (r + k : ℕ) + ((B + 1).choose 2 : ℕ) +
        ((r + k + 1).choose 2 : ℕ)) =
      root N ^ ((B.choose 2 : ℤ) - 2 - (C + B + 1).choose 2 - (C + B) * r) * root N *
        ((root N ^ (C + B))⁻¹) ^ k * root N ^ (C + B + r + k + 1).choose 2 := by
    rw [inv_pow, ← pow_mul, add_assoc (C + B) r k, choose_two_runs (C + B), choose_two_succ B]
    nth_rw 3 [← zpow_one (root N)]
    simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
    congr 1
    simp only [crossingExponent, cond_false]
    push_cast
    ring
  have h2 : root N ^ (crossingExponent false k l E + ((l + 1).choose 2 : ℕ) +
        ((E + 1).choose 2 : ℕ)) =
      root N ^ l.choose 2 * root N ^ (E + 1).choose 2 * (root N)⁻¹ := by
    rw [choose_two_succ l, ← zpow_neg_one (root N)]
    simp only [← zpow_natCast (root N), ← zpow_add₀ hq0]
    congr 1
    simp only [crossingExponent, cond_false]
    push_cast
    ring
  have hS : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hs : ∀ n : ℕ, (-1 : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  have ht : ∀ n : ℕ, root N ^ n ≠ 0 := fun n => pow_ne_zero _ hq0
  have := hp C (by omega)
  have := hp B (by omega)
  have := hp k (by omega)
  have := hp l (by omega)
  have := hp (r - l) (by omega)
  have := hp (r + k) (by omega)
  have := hp (C + B + r + k) h
  rw [kashaevWeight, kashaevWeight, if_pos (by omega), if_pos (by omega), h1, h2,
    show N - 1 - C - B - (r + k) = N - 1 - (C + B + r + k) by omega,
    show N - 1 - k - l - E = r - l by omega, e1, e2, pow_add (-1 : ℂ) B, pow_add (-1 : ℂ) l,
    pow_add (-1 : ℂ) (C + B + r), pow_add (-1 : ℂ) (C + B), pow_add (-1 : ℂ) C,
    pow_add (-1 : ℂ) r]
  field_simp
  linear_combination -(hS C)

/-- The three inner sums of the crossings. -/
theorem sum_crossings {g B C r : ℕ} (hB : B ≤ g) (h : g + C + r < N) :
    ∑ k ∈ range (N - (C + B + r)), ∑ c ∈ range (g + 1), ∑ l ∈ range (r + 1),
      kashaevWeight N true c 0 (g - c) *
        (kashaevWeight N false C B (r + k) *
          (kashaevWeight N true (g - B) 0 (g + C + r - (g - B)) *
            (kashaevWeight N false k l (N - 1 - (r + k)) *
              positiveSum N (N - 1 - (g + C + r - c - l))))) =
      ∑ a ∈ range N, (N : ℂ) ^ 2 * ((-1) ^ (a + g) * root N ^ (((a + 1).choose 2 : ℤ) -
          a * (g + C + r + 1) + g + (g - B).choose 2 + B.choose 2 - (C + B) * r)) *
        (qPochhammer (root N) (g + C + r) * qPochhammer (root N) (a + g) *
          qPochhammer (root N) (a + r) /
            (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (g - B) * qPochhammer (root N) B *
              qPochhammer (root N) C * qPochhammer (root N) (C + B) *
                qPochhammer (root N) r ^ 2)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set h' := g + C + r with hh'
  set j := C + B with hj
  set u := g - B with hu
  set K : ℕ → ℂ := fun a => (-1) ^ C * root N ^ ((B.choose 2 : ℤ) - 2 - (j + 1).choose 2 -
      j * r) / (qPochhammer (root N) C * qPochhammer (root N) B) *
    (root N ^ (g + 1) * qPochhammer (root N) g) *
    ((-1) ^ u * root N ^ (h' + 1 + u.choose 2) * qPochhammer (root N) h' /
      (qPochhammer (root N) u * qPochhammer (root N) (j + r))) *
    (N * root N * ((root N ^ (a + 1)) ^ (h' + 1))⁻¹ * (-1) ^ a * root N ^ (a + 1).choose 2 /
      qPochhammer (root N) a) with hK
  set X : ℕ → ℕ → ℕ → ℂ := fun a n c => (-1) ^ c * root N ^ c.choose 2 *
    (root N ^ (a + 1)) ^ c / (qPochhammer (root N) c * qPochhammer (root N) (n - c)) with hX
  set Z : ℕ → ℂ := fun k => ((root N ^ j)⁻¹) ^ k *
    (qPochhammer (root N) (j + r + k) / qPochhammer (root N) k) with hZ
  have hterm : ∀ k ∈ range (N - (j + r)), ∀ c ∈ range (g + 1), ∀ l ∈ range (r + 1),
      kashaevWeight N true c 0 (g - c) * (kashaevWeight N false C B (r + k) *
        (kashaevWeight N true u 0 (h' - u) * (kashaevWeight N false k l (N - 1 - (r + k)) *
          positiveSum N (N - 1 - (h' - c - l))))) =
      ∑ a ∈ range N, K a * Z k * X a g c * X a r l := by
    intro k hk c hc l hl
    rw [mem_range] at hk hc hl
    have h1 := kashaevWeight_false_mul (C := C) (B := B) (r := r) (k := k) (l := l)
      (show C + B + r + k < N by omega) (by omega)
    rw [← hj, show ((C : ℤ) + B) = (j : ℤ) by omega] at h1
    set w₁ := kashaevWeight N false C B (r + k) with hw₁
    set w₂ := kashaevWeight N false k l (N - 1 - (r + k)) with hw₂
    rw [kashaevWeight_true_zero (show c + (g - c) < N by omega),
      kashaevWeight_true_zero (show u + (h' - u) < N by omega), positiveSum_eq (by omega),
      show c + (g - c) = g by omega, show u + (h' - u) = h' by omega,
      show h' - u = j + r by omega]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hx : root N ^ (N - 1 - (h' - c - l) + 1) * (root N ^ (N - 1 - (h' - c - l))) ^ a =
        root N * ((root N ^ (a + 1)) ^ (h' + 1))⁻¹ * (root N ^ (a + 1)) ^ c *
          (root N ^ (a + 1)) ^ l := by
      simp only [← pow_mul]
      nth_rw 3 [← zpow_one (root N)]
      simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
      refine Canon.Kashaev.zpow_eq_zpow hq ⟨(a : ℤ) + 1, ?_⟩
      have : ((N - 1 - (h' - c - l) : ℕ) : ℤ) = (N : ℤ) - 1 - h' + c + l := by omega
      push_cast
      rw [this]
      ring
    simp only [hK, hX, hZ, pow_add (root N) (g + 1), pow_add (root N) (h' + 1)]
    linear_combination (norm := ring) ((-1 : ℂ) ^ c * root N ^ (g + 1) * root N ^ c.choose 2 *
      qPochhammer (root N) g / (qPochhammer (root N) c * qPochhammer (root N) (g - c)) *
      ((-1) ^ u * root N ^ (h' + 1) * root N ^ u.choose 2 * qPochhammer (root N) h' /
        (qPochhammer (root N) u * qPochhammer (root N) (j + r))) *
      (N * (root N ^ (N - 1 - (h' - c - l) + 1) * (root N ^ (N - 1 - (h' - c - l))) ^ a) *
        (-1) ^ a * root N ^ (a + 1).choose 2 / qPochhammer (root N) a)) * h1 +
      ((-1 : ℂ) ^ C * root N ^ ((B.choose 2 : ℤ) - 2 - (j + 1).choose 2 - j * r) /
          (qPochhammer (root N) C * qPochhammer (root N) B) *
        (((root N ^ j)⁻¹) ^ k * (qPochhammer (root N) (j + r + k) / qPochhammer (root N) k)) *
        ((-1) ^ l * root N ^ l.choose 2 /
          (qPochhammer (root N) l * qPochhammer (root N) (r - l))) *
        ((-1) ^ c * root N ^ (g + 1) * root N ^ c.choose 2 *
          qPochhammer (root N) g / (qPochhammer (root N) c * qPochhammer (root N) (g - c))) *
        ((-1) ^ u * root N ^ (h' + 1) * root N ^ u.choose 2 * qPochhammer (root N) h' /
          (qPochhammer (root N) u * qPochhammer (root N) (j + r))) *
        (N * (-1) ^ a * root N ^ (a + 1).choose 2 / qPochhammer (root N) a)) * hx
  rw [sum_congr rfl fun k hk => sum_congr rfl fun c hc => sum_congr rfl fun l hl =>
      hterm k hk c hc l hl,
    sum_congr rfl fun k _ => (sum_congr rfl fun c _ => sum_comm).trans sum_comm, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  have hsum : ∀ n, n < N → ∑ c ∈ range (n + 1), X a n c =
      qPochhammer (root N) (a + n) / (qPochhammer (root N) a * qPochhammer (root N) n) := by
    intro n hn
    have := hp a ha
    simp only [hX]
    rw [sum_div_qPochhammer_eq_quotient hq hn ha]
  have hZ' : ∑ k ∈ range (N - (j + r)), Z k = N * ((-1) ^ j * root N ^ (j + 1).choose 2) /
      qPochhammer (root N) j * (qPochhammer (root N) (j + r) / qPochhammer (root N) r) := by
    have e : qPochhammer (root N) (N - 1 - j) =
        N * ((-1) ^ j * root N ^ (j + 1).choose 2) / qPochhammer (root N) j := by
      rw [eq_div_iff (hp j (by omega)), qPochhammer_reflect (by omega)]
    rw [sum_shift (by omega) (by omega), descSymbol_eq_div hq (by omega) (by omega),
      Nat.add_sub_cancel_left, e]
  simp only [← mul_sum, ← sum_mul]
  rw [hsum g (by omega), hsum r (by omega), hZ']
  have hx : root N ^ ((B.choose 2 : ℤ) - 2 - (j + 1).choose 2 - j * r) * root N ^ (g + 1) *
      root N ^ (h' + 1 + u.choose 2) * root N * ((root N ^ (a + 1)) ^ (h' + 1))⁻¹ *
        root N ^ (a + 1).choose 2 * root N ^ (j + 1).choose 2 =
      root N ^ (((a + 1).choose 2 : ℤ) - a * (g + C + r + 1) + g + u.choose 2 + B.choose 2 -
        (C + B) * r) := by
    rw [← pow_mul]
    nth_rw 4 [← zpow_one (root N)]
    simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
    congr 1
    push_cast [hh', hj]
    ring
  have hs : (-1 : ℂ) ^ (a + g) = (-1) ^ a * (-1) ^ u * ((-1) ^ C * (-1) ^ j) := by
    rw [show a + g = a + u + B by omega, hj]
    have : ((-1 : ℂ) ^ C) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [pow_add]
    linear_combination -((-1 : ℂ) ^ a * (-1) ^ u * (-1) ^ B) * this
  have hc : qPochhammer (root N) g / qPochhammer (root N) g *
      (qPochhammer (root N) (j + r) / qPochhammer (root N) (j + r)) = 1 := by
    rw [div_self (hp g (by omega)), div_self (hp (j + r) (by omega)), one_mul]
  simp only [hK]
  rw [← hx, hs]
  refine Eq.trans ?_ ((congrArg (fun t => t * _) hc).trans (one_mul _))
  ring

/-- The sum over the jump `B` at a residue `j`, turned round. -/
theorem sum_jumps (a : ℕ) {u r : ℕ} (h : u + r < N) :
    ∑ j ∈ range (N - u - r), ∑ B ∈ range (j + 1),
      (N : ℂ) ^ 2 * ((-1) ^ (a + (u + B)) * root N ^ (((a + 1).choose 2 : ℤ) -
          a * (((u + B : ℕ) : ℤ) + ((j - B : ℕ) : ℤ) + r + 1) + ((u + B : ℕ) : ℤ) +
            (u + B - B).choose 2 + B.choose 2 - (((j - B : ℕ) : ℤ) + B) * r)) *
        (qPochhammer (root N) (u + B + (j - B) + r) * qPochhammer (root N) (a + (u + B)) *
          qPochhammer (root N) (a + r) /
            (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (u + B - B) *
              qPochhammer (root N) B * qPochhammer (root N) (j - B) *
                qPochhammer (root N) (j - B + B) * qPochhammer (root N) r ^ 2)) =
      ∑ l ∈ range (N - u - r), (N : ℂ) ^ 3 * ((-1) ^ (u + r) * root N ^
          (((a * a + (r + 1).choose 2 + (u + 1).choose 2 + l * l + u * l + l : ℕ) : ℤ) -
            a * u - l * r)) *
        (qPochhammer (root N) (a + u) * descSymbol (root N) (u + l + r) (a + r) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
            qPochhammer (root N) l ^ 2)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set z := root N ^ (a + u + 1) with hz
  set F : ℕ → ℕ → ℂ := fun j l => (N : ℂ) ^ 2 * ((-1) ^ (a + u) * root N ^
      (((a + 1).choose 2 : ℤ) - a * (u + r + 1) + (u + 1).choose 2 - (a + r) * j)) *
    qPochhammer (root N) (u + j + r) * (qPochhammer (root N) (a + r) *
      qPochhammer (root N) (a + u) /
        (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2)) *
    (root N ^ (l * l) * z ^ l / (qPochhammer (root N) l ^ 2 * qPochhammer (root N) (j - l)))
    with hF
  have hj : ∀ j ∈ range (N - u - r), ∑ B ∈ range (j + 1),
      (N : ℂ) ^ 2 * ((-1) ^ (a + (u + B)) * root N ^ (((a + 1).choose 2 : ℤ) -
          a * (((u + B : ℕ) : ℤ) + ((j - B : ℕ) : ℤ) + r + 1) + ((u + B : ℕ) : ℤ) +
            (u + B - B).choose 2 + B.choose 2 - (((j - B : ℕ) : ℤ) + B) * r)) *
        (qPochhammer (root N) (u + B + (j - B) + r) * qPochhammer (root N) (a + (u + B)) *
          qPochhammer (root N) (a + r) /
            (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (u + B - B) *
              qPochhammer (root N) B * qPochhammer (root N) (j - B) *
                qPochhammer (root N) (j - B + B) * qPochhammer (root N) r ^ 2)) =
      ∑ l ∈ range (j + 1), F j l := by
    intro j hj
    rw [mem_range] at hj
    have hT := sum_sq_div_qPochhammer_eq hq (show j + 0 < N by omega) z
    simp only [add_zero, pow_zero, inv_one, mul_one, zero_mul] at hT
    rw [eq_div_iff (hp j (by omega))] at hT
    calc _ = (N : ℂ) ^ 2 * ((-1) ^ (a + u) * root N ^
          (((a + 1).choose 2 : ℤ) - a * (u + r + 1) + (u + 1).choose 2 - (a + r) * j)) *
        qPochhammer (root N) (u + j + r) * (qPochhammer (root N) (a + r) *
          qPochhammer (root N) (a + u) / (qPochhammer (root N) a ^ 3 *
            qPochhammer (root N) u * qPochhammer (root N) r ^ 2)) / qPochhammer (root N) j *
          ∑ B ∈ range (j + 1), (-1) ^ B * root N ^ (B + 1).choose 2 *
            (∏ i ∈ range B, (1 - z * root N ^ i)) /
              (qPochhammer (root N) B * qPochhammer (root N) (j - B)) := by
          rw [mul_sum]
          refine sum_congr rfl fun B hB => ?_
          rw [mem_range] at hB
          have hB' : root N ^ (((a + 1).choose 2 : ℤ) -
              a * (((u + B : ℕ) : ℤ) + ((j - B : ℕ) : ℤ) + r + 1) + ((u + B : ℕ) : ℤ) +
                u.choose 2 + B.choose 2 - (((j - B : ℕ) : ℤ) + B) * r) =
              root N ^ (((a + 1).choose 2 : ℤ) - a * (u + r + 1) + (u + 1).choose 2 -
                (a + r) * j) * root N ^ (B + 1).choose 2 := by
            rw [← zpow_natCast (root N), ← zpow_add₀ hq0]
            congr 1
            push_cast [Nat.cast_sub (show B ≤ j by omega), choose_two_succ]
            ring
          have hP : qPochhammer (root N) (a + (u + B)) =
              qPochhammer (root N) (a + u) * ∏ i ∈ range B, (1 - z * root N ^ i) := by
            rw [← add_assoc, hz, qPochhammer_mul_prod]
          rw [Nat.add_sub_cancel, hB', hP, show u + B + (j - B) = u + j by omega,
            show j - B + B = j by omega, ← add_assoc, pow_add _ (a + u)]
          ring
      _ = _ := by
          rw [← hT, mul_comm _ (qPochhammer (root N) j), ← mul_assoc,
            div_mul_cancel₀ _ (hp j (by omega)), mul_sum]
          refine sum_congr rfl fun l _ => ?_
          simp only [hF]
          ring
  rw [sum_congr rfl hj, show N - u - r = (N - u - r - 1) + 1 by omega, sum_triangle]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hk : ∀ s ∈ range (N - u - r - 1 - l + 1), F (l + s) l =
      (N : ℂ) ^ 2 * ((-1) ^ (a + u) * root N ^ ((((a + 1).choose 2 : ℕ) : ℤ) -
          a * (u + r + 1) + (u + 1).choose 2 - (a + r) * l + l * l + (a + u + 1) * l)) *
        (qPochhammer (root N) (a + r) * qPochhammer (root N) (a + u) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
            qPochhammer (root N) l ^ 2)) *
        (((root N ^ (a + r))⁻¹) ^ s *
          (qPochhammer (root N) (u + l + r + s) / qPochhammer (root N) s)) := by
    intro s _
    have he : root N ^ (((a + 1).choose 2 : ℤ) - a * (u + r + 1) + (u + 1).choose 2 -
        (a + r) * ((l + s : ℕ) : ℤ)) * (root N ^ (l * l) * z ^ l) =
        root N ^ ((((a + 1).choose 2 : ℕ) : ℤ) - a * (u + r + 1) + (u + 1).choose 2 -
          (a + r) * l + l * l + (a + u + 1) * l) * ((root N ^ (a + r))⁻¹) ^ s := by
      rw [hz, inv_pow, ← pow_mul, ← pow_mul]
      simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
      congr 1
      push_cast
      ring
    simp only [hF]
    rw [Nat.add_sub_cancel_left, show u + (l + s) + r = u + l + r + s by omega]
    linear_combination (norm := ring) ((N : ℂ) ^ 2 * (-1) ^ (a + u) *
      (qPochhammer (root N) (a + r) * qPochhammer (root N) (a + u) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
            qPochhammer (root N) l ^ 2)) *
      (qPochhammer (root N) (u + l + r + s) / qPochhammer (root N) s)) * he
  rw [sum_congr rfl hk, ← mul_sum,
    show N - u - r - 1 - l + 1 = N - (u + l + r) by omega]
  rcases lt_or_ge (a + r) N with har | har
  swap
  · rw [qPochhammer_eq_zero hq (NeZero.pos N) har,
      descSymbol_eq_zero (show u + l + r < a + r by omega)]
    simp
  rw [sum_shift (by omega) har]
  have hr := qPochhammer_reflect har
  have he : root N ^ ((((a + 1).choose 2 : ℕ) : ℤ) - a * (u + r + 1) + (u + 1).choose 2 -
      (a + r) * l + l * l + (a + u + 1) * l) * root N ^ (a + r + 1).choose 2 =
      root N ^ (((a * a + (r + 1).choose 2 + (u + 1).choose 2 + l * l + u * l + l : ℕ) : ℤ) -
        a * u - l * r) := by
    rw [← zpow_natCast (root N), ← zpow_add₀ hq0, choose_two_runs]
    congr 1
    have h2 : ((a : ℤ) ^ 2 + a) = ((a + 1).choose 2 : ℕ) + ((a + 1).choose 2 : ℕ) := by
      exact_mod_cast sq_add_self a
    push_cast
    linear_combination -h2
  have hs : (-1 : ℂ) ^ (a + u) * (-1) ^ (a + r) = (-1) ^ (u + r) := by
    rw [← pow_add, show a + u + (a + r) = 2 * a + (u + r) by omega, pow_add, pow_mul]
    simp
  rw [← he, ← hs]
  linear_combination (norm := ring) ((N : ℂ) ^ 2 * (-1) ^ (a + u) * root N ^
      ((((a + 1).choose 2 : ℕ) : ℤ) - a * (u + r + 1) + (u + 1).choose 2 - (a + r) * l + l * l +
        (a + u + 1) * l) * qPochhammer (root N) (a + u) *
      descSymbol (root N) (u + l + r) (a + r) /
    (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
      qPochhammer (root N) l ^ 2)) * hr

/-- The sums over two residues, turned into the sums of a slice. -/
theorem sum_residues {u l : ℕ} (h : u + l < N) :
    ∑ r ∈ range (N - u - l), ∑ a ∈ range N, (N : ℂ) ^ 3 * ((-1) ^ (u + r) * root N ^
          (((a * a + (r + 1).choose 2 + (u + 1).choose 2 + l * l + u * l + l : ℕ) : ℤ) -
            a * u - l * r)) *
        (qPochhammer (root N) (a + u) * descSymbol (root N) (u + l + r) (a + r) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
            qPochhammer (root N) l ^ 2)) =
      ∑ t ∈ range (N - u - l), ∑ m ∈ range (u + 1), (N : ℂ) ^ 2 * ((-1) ^ l * root N ^
          ((((l + 1).choose 2 + m * m : ℕ) : ℤ) - (u + l) * t - u * m)) *
        (qPochhammer (root N) (u + t) * qPochhammer (root N) (u + l + t) /
          (qPochhammer (root N) l ^ 2 * qPochhammer (root N) t * qPochhammer (root N) m ^ 2 *
            qPochhammer (root N) (u - m) * qPochhammer (root N) (u + l - m))) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set d := u + l with hd
  set M := N - 1 - d with hM
  set K : ℂ := (N : ℂ) ^ 3 * (-1) ^ u * root N ^ ((u + 1).choose 2 + l * l + u * l + l) /
    (qPochhammer (root N) u * qPochhammer (root N) l ^ 2) with hK
  have hmixed : mixedSum N u d = qPochhammer (root N) u * ∑ m ∈ range (u + 1),
      root N ^ (m * m) * ((root N ^ u)⁻¹) ^ m / (qPochhammer (root N) m ^ 2 *
        qPochhammer (root N) (u - m) * qPochhammer (root N) (d - m)) := by
    rw [mixedSum, mul_sum, ← sum_subset (s₁ := range (u + 1)) (range_subset_range.2 (by omega))
      fun m _ hm => by
        rw [mem_range] at hm
        simp [descSymbol_eq_zero (show u < m by omega)]]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [descSymbol_eq_div hq (show m ≤ u by omega) (by omega)]
    ring
  have hr : ∀ r ∈ range (M + 1), ∑ a ∈ range N, (N : ℂ) ^ 3 * ((-1) ^ (u + r) * root N ^
          (((a * a + (r + 1).choose 2 + (u + 1).choose 2 + l * l + u * l + l : ℕ) : ℤ) -
            a * u - l * r)) *
        (qPochhammer (root N) (a + u) * descSymbol (root N) (d + r) (a + r) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) u * qPochhammer (root N) r ^ 2 *
            qPochhammer (root N) l ^ 2)) =
      K * (qPochhammer (root N) u / qPochhammer (root N) d * mixedSum N u d) *
        ((-1) ^ r * root N ^ (r + 1).choose 2 * ((root N ^ l)⁻¹) ^ r *
          qPochhammer (root N) (d + r) / qPochhammer (root N) r ^ 2) := by
    intro r hr
    rw [mem_range] at hr
    rw [← sum_cube_eq_mixedSum u (show d < N by omega), mul_sum, sum_mul,
      ← sum_subset (s₁ := range (d + 1)) (range_subset_range.2 (by omega)) fun a _ ha => by
        rw [mem_range] at ha
        simp [descSymbol_eq_zero (show d + r < a + r by omega)]]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have he : root N ^ (((a * a + (r + 1).choose 2 + (u + 1).choose 2 + l * l + u * l + l : ℕ) :
        ℤ) - a * u - l * r) =
        root N ^ ((u + 1).choose 2 + l * l + u * l + l) * root N ^ (a * a) *
          ((root N ^ u)⁻¹) ^ a * (root N ^ (r + 1).choose 2 * ((root N ^ l)⁻¹) ^ r) := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
      congr 1
      push_cast
      ring
    rw [he, descSymbol_eq_div hq (by omega) (by omega), Nat.add_sub_add_right, hK,
      pow_add (-1 : ℂ)]
    ring
  have hR : ∑ r ∈ range (M + 1), (-1) ^ r * root N ^ (r + 1).choose 2 * ((root N ^ l)⁻¹) ^ r *
        qPochhammer (root N) (d + r) / qPochhammer (root N) r ^ 2 =
      qPochhammer (root N) d / (N * qPochhammer (root N) u) * ((-1) ^ d *
        ∑ t ∈ range (M + 1), root N ^ (-((d + 1).choose 2 : ℤ) - d * t) *
          qPochhammer (root N) (u + t) * qPochhammer (root N) (d + t) /
            qPochhammer (root N) t) := by
    have hT := sum_sq_div_qPochhammer_eq hq (show M + 0 < N by omega) (root N ^ (u + 1))
    simp only [add_zero, pow_zero, inv_one, mul_one, zero_mul] at hT
    calc _ = N * ((-1) ^ d * root N ^ (d + 1).choose 2) * ∑ r ∈ range (M + 1),
          root N ^ (r * r) * (root N ^ (u + 1)) ^ r /
            (qPochhammer (root N) r * qPochhammer (root N) r *
              qPochhammer (root N) (M - r)) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          rw [mem_range] at hr
          have h' := qPochhammer_reflect (show d + r < N by omega)
          rw [show N - 1 - (d + r) = M - r by omega, mul_comm,
            ← eq_div_iff (hp _ (by omega))] at h'
          have hx : root N ^ (r + 1).choose 2 * ((root N ^ l)⁻¹) ^ r *
              root N ^ (d + r + 1).choose 2 =
              root N ^ (d + 1).choose 2 * (root N ^ (r * r) * (root N ^ (u + 1)) ^ r) := by
            rw [inv_pow, ← pow_mul, ← pow_mul]
            simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
            congr 1
            have h2 : ((r : ℤ) ^ 2 + r) = ((r + 1).choose 2 : ℕ) + ((r + 1).choose 2 : ℕ) := by
              exact_mod_cast sq_add_self r
            rw [choose_two_runs d r]
            push_cast [hd]
            linear_combination -h2
          have hS : ((-1 : ℂ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
          rw [h', pow_add (-1 : ℂ) d r]
          linear_combination (norm := ring) ((N : ℂ) * (-1) ^ d /
            (qPochhammer (root N) r ^ 2 * qPochhammer (root N) (M - r))) *
            (((-1 : ℂ) ^ r) ^ 2 * hx +
              root N ^ (d + 1).choose 2 * (root N ^ (r * r) * (root N ^ (u + 1)) ^ r) * hS)
      _ = _ := by
          have hd' := qPochhammer_reflect (show d < N by omega)
          rw [← hM, mul_comm, ← eq_div_iff (hp M (by omega))] at hd'
          rw [hT, hd']
          simp only [mul_sum, sum_div]
          refine sum_congr rfl fun t ht => ?_
          rw [mem_range] at ht
          have hP : ∏ i ∈ range t, (1 - root N ^ (u + 1) * root N ^ i) =
              qPochhammer (root N) (u + t) / qPochhammer (root N) u := by
            rw [eq_div_iff (hp u (by omega)), mul_comm, qPochhammer_mul_prod]
          have h' := qPochhammer_reflect (show d + t < N by omega)
          rw [show N - 1 - (d + t) = M - t by omega, ← eq_div_iff (hp _ (by omega))] at h'
          have hx : root N ^ (t + 1).choose 2 =
              root N ^ (-((d + 1).choose 2 : ℤ) - d * t) * root N ^ (d + t + 1).choose 2 := by
            rw [← zpow_natCast (root N), ← zpow_natCast (root N), ← zpow_add₀ hq0,
              choose_two_runs d t]
            congr 1
            push_cast
            ring
          have hS : ((-1 : ℂ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
          have := hp (d + t) (by omega)
          have := hp t (by omega)
          have := hp u (by omega)
          have := hp M (by omega)
          have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
          have := pow_ne_zero ((d + t + 1).choose 2) hq0
          have : (-1 : ℂ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
          have : (-1 : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
          rw [hP, h', hx, pow_add (-1 : ℂ) d t]
          field_simp
          rw [hS]
          ring
  rw [show N - u - l = M + 1 by omega, sum_congr rfl hr, ← mul_sum, hR, hmixed]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => sum_congr rfl fun m _ => ?_
  have hu : (qPochhammer (root N) u / qPochhammer (root N) u) ^ 2 *
      (qPochhammer (root N) d / qPochhammer (root N) d) * ((N : ℂ) / N) = 1 := by
    rw [div_self (hp u (by omega)), div_self (hp d (by omega)),
      div_self (Nat.cast_ne_zero.2 (NeZero.ne N)), one_pow, one_mul, one_mul]
  have he : root N ^ ((((l + 1).choose 2 + m * m : ℕ) : ℤ) - d * t - u * m) =
      root N ^ ((u + 1).choose 2 + l * l + u * l + l) * root N ^ (m * m) *
        ((root N ^ u)⁻¹) ^ m * root N ^ (-((d + 1).choose 2 : ℤ) - d * t) := by
    rw [inv_pow, ← pow_mul]
    simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
    congr 1
    have h2 : ((l : ℤ) ^ 2 + l) = ((l + 1).choose 2 : ℕ) + ((l + 1).choose 2 : ℕ) := by
      exact_mod_cast sq_add_self l
    rw [hd, choose_two_runs u l]
    push_cast
    linear_combination -h2
  have hs : (-1 : ℂ) ^ l = (-1) ^ u * (-1) ^ d := by
    rw [← pow_add, show u + d = 2 * u + l by omega, pow_add, pow_mul]
    simp
  rw [hK, ← Nat.cast_add u l, he, hs]
  refine Eq.trans ?_ ((congrArg (fun x => x * _) hu).trans (one_mul _))
  ring

omit [NeZero N] in
/-- The residues of the crossings by those of the inner sums. -/
theorem sum_crossings_residues (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ g ∈ range N, ∑ B ∈ range (g + 1), ∑ C ∈ range N, ∑ r ∈ range (N - g - C),
        ∑ a ∈ range N, G g B C r a =
      ∑ a ∈ range N, ∑ u ∈ range N, ∑ r ∈ range (N - u), ∑ j ∈ range (N - u - r),
        ∑ B ∈ range (j + 1), G (u + B) B (j - B) r a := by
  simp only [sum_sigma']
  refine sum_nbij'
    (fun p => ⟨p.2.2.2.2, p.1 - p.2.1, p.2.2.2.1, p.2.2.1 + p.2.1, p.2.1⟩)
    (fun p => ⟨p.2.1 + p.2.2.2.2, p.2.2.2.2, p.2.2.2.1 - p.2.2.2.2, p.2.2.1, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨x₁, x₂, x₃, x₄, x₅⟩ hx
  all_goals simp only [mem_sigma, mem_range, Sigma.mk.injEq, heq_eq_eq, true_and, and_true]
    at hx ⊢
  · and_intros <;> omega
  · and_intros <;> omega
  · omega
  · omega
  · rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]

omit [NeZero N] in
/-- The order of the sums over three residues. -/
theorem sum_residues_comm (G : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ a ∈ range N, ∑ u ∈ range N, ∑ r ∈ range (N - u), ∑ l ∈ range (N - u - r), G a u r l =
      ∑ u ∈ range N, ∑ l ∈ range (N - u), ∑ r ∈ range (N - u - l), ∑ a ∈ range N, G a u r l := by
  simp only [sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2.1, p.2.2.2, p.2.2.1, p.1⟩)
    (fun p => ⟨p.2.2.2, p.1, p.2.2.1, p.2.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨x₁, x₂, x₃, x₄⟩ hx
  all_goals simp only [mem_sigma, mem_range] at hx ⊢
  all_goals omega

omit [NeZero N] in
/-- The residues left by the word by those of the slices. -/
theorem sum_slices (G : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hG : ∀ y a k m, m ≤ y → G y a k m ≠ 0 → k + m ≤ y ∧ y + (a - k) < N) :
    ∑ u ∈ range N, ∑ l ∈ range (N - u), ∑ t ∈ range (N - u - l), ∑ m ∈ range (u + 1),
        G (u + t) (u + l - m) (u - m) m =
      ∑ y ∈ range N, ∑ a ∈ range N, ∑ k ∈ range (a + 1), ∑ m ∈ range (y + 1), G y a k m := by
  simp only [sum_sigma']
  rw [← sum_filter_of_ne (s := (range N).sigma fun y => (range N).sigma fun a =>
      (range (a + 1)).sigma fun _ => range (y + 1))
    (p := fun p => p.2.2.1 + p.2.2.2 ≤ p.1 ∧ p.1 + (p.2.1 - p.2.2.1) < N)
    fun p hs hp => hG _ _ _ _ (by simp only [mem_sigma, mem_range] at hs; omega) hp]
  refine sum_nbij'
    (fun p => ⟨p.1 + p.2.2.1, p.1 + p.2.1 - p.2.2.2, p.1 - p.2.2.2, p.2.2.2⟩)
    (fun p => ⟨p.2.2.1 + p.2.2.2, p.2.1 - p.2.2.1, p.1 - (p.2.2.1 + p.2.2.2), p.2.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨x₁, x₂, x₃, x₄⟩ hx
  all_goals simp only [mem_filter, mem_sigma, mem_range, Sigma.mk.injEq, heq_eq_eq, and_true]
    at hx ⊢
  all_goals omega

/-- The sum of the data in its slices. -/
theorem sum_indices_eq :
    ∑ k ∈ sumData.indices N, sumData.summand N k = ∑ y ∈ range N, ∑ a ∈ range N,
      (N : ℂ) ^ 2 * ((-1) ^ a * root N ^ (a + 1).choose 2) / qPochhammer (root N) a *
        sliceSum N a y := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  rw [sum_congr rfl fun y hy => sum_congr rfl fun a ha =>
    (sum_data_slice (mem_range.1 ha) (mem_range.1 hy)).symm]
  simp only [sum_sigma']
  rw [← sum_filter_of_ne (s := (range N).sigma fun y => (range N).sigma fun _ =>
      (range (y + 1)).sigma fun _ => range N)
    (p := fun p => p.2.1 + p.2.2.2 < N ∧ p.2.2.2 + p.2.2.1 < N) fun p _ hp => ?_]
  · refine sum_nbij'
      (fun k => ⟨N - 1 - (k 3).toNat, (k 0).toNat, (k 2).toNat, (k 1).toNat⟩)
      (fun p => ![(p.2.1 : ℤ), p.2.2.2, p.2.2.1, (N - 1 - p.1 : ℕ)]) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_indices] at hk
      simp only [mem_filter, mem_sigma, mem_range]
      omega
    · rintro ⟨y, a, d, b⟩ hp
      simp only [mem_filter, mem_sigma, mem_range] at hp
      simp only [mem_indices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · intro k hk
      rw [mem_indices] at hk
      simp only [funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | omega | (show _ = k 3; omega)
    · rintro ⟨y, a, d, b⟩ hp
      simp only [mem_filter, mem_sigma, mem_range] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.toNat_natCast,
        Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · intro k hk
      rw [mem_indices] at hk
      have hk' : k = ![((k 0).toNat : ℤ), (k 1).toNat, (k 2).toNat, (k 3).toNat] := by
        funext i
        fin_cases i <;> simp [hk]
      conv_lhs => rw [hk']
      rw [summand_eq (NeZero.ne N) _ _ _ _ (show (k 0).toNat < N by omega),
        show N - 1 - (N - 1 - (k 3).toNat) = (k 3).toNat by omega]
  · contrapose! hp
    rcases lt_or_ge (p.2.1 + p.2.2.2) N with h | h
    · simp [qPochhammer_eq_zero hq (NeZero.pos N) (hp h)]
    · simp [qPochhammer_eq_zero hq (NeZero.pos N) h]

/-- The sum of the word is the sum of the data up to a power of `q`. -/
theorem openSum_word_eq_sum_indices :
    openSum (n := 3) N word =
      root N ^ (-2 : ℤ) * ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  rw [openSum_word, sum_indices_eq]
  refine congrArg _ ?_
  rw [sum_congr rfl fun g hg => sum_congr rfl fun B hB => sum_congr rfl fun C _ =>
      sum_congr rfl fun r hr => sum_crossings (g := g) (B := B) (C := C) (r := r)
        (Nat.lt_succ_iff.1 (mem_range.1 hB)) (by rw [mem_range] at hr; omega),
    sum_crossings_residues]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun u hu => sum_congr rfl fun r hr =>
      sum_jumps a (u := u) (r := r) (by rw [mem_range] at hu hr; omega),
    sum_residues_comm,
    sum_congr rfl fun u hu => sum_congr rfl fun l hl =>
      sum_residues (u := u) (l := l) (by rw [mem_range] at hu hl; omega)]
  refine Eq.trans ?_ (sum_congr rfl fun y _ => sum_congr rfl fun a ha =>
    ((mul_sum _ _ _).trans (sum_congr rfl fun k _ => mul_sum _ _ _)).symm.trans
      (congrArg (_ * ·) (sum_word_slice (mem_range.1 ha) y)))
  rw [← sum_slices]
  · refine sum_congr rfl fun u hu => sum_congr rfl fun l hl => sum_congr rfl fun t ht =>
      sum_congr rfl fun m hm => ?_
    rw [mem_range] at hu hl ht hm
    obtain ⟨k, rfl⟩ : ∃ k, u = k + m := ⟨u - m, by omega⟩
    rw [Nat.add_sub_cancel, show k + m + l - m = k + l by omega,
      show k + m + t + (k + l - k) = k + m + l + t by omega, Nat.add_sub_cancel_left,
      show k + m + t - m = k + t by omega,
      descSymbol_eq_div hq (show k ≤ k + t by omega) (by omega), Nat.add_sub_cancel_left]
    have he : root N ^ ((((l + 1).choose 2 + m * m : ℕ) : ℤ) -
        (((k + m : ℕ) : ℤ) + l) * t - ((k + m : ℕ) : ℤ) * m) =
        root N ^ (k + l + 1).choose 2 * (root N ^ k.choose 2 * (root N ^ (m * m) *
          ((root N ^ (k + m + t))⁻¹) ^ (k + l + m) * (root N ^ (k + l)) ^ m)) := by
      rw [inv_pow, ← pow_mul, ← pow_mul]
      simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
      congr 1
      have h2 : ((k : ℤ) ^ 2 + k) = ((k + 1).choose 2 : ℕ) + ((k + 1).choose 2 : ℕ) := by
        exact_mod_cast sq_add_self k
      rw [choose_two_runs k l, choose_two_succ k]
      rw [choose_two_succ k] at h2
      push_cast at h2 ⊢
      linear_combination h2
    have hs : (-1 : ℂ) ^ l = (-1) ^ (k + l) * (-1) ^ k := by
      rw [← pow_add, show k + l + k = 2 * k + l by omega, pow_add, pow_mul]
      simp
    have hc : qPochhammer (root N) (k + t) / qPochhammer (root N) (k + t) = 1 :=
      div_self (Canon.Kashaev.qPochhammer_ne_zero hq (by omega))
    rw [he, hs]
    refine Eq.symm (Eq.trans ?_ ((congrArg (fun x => x * _) hc).trans (one_mul _)))
    ring
  · intro y a k m hm h
    by_contra hc
    apply h
    rcases lt_or_ge (y + (a - k)) N with h' | h'
    · simp [descSymbol_eq_zero (show y - m < k by omega)]
    · simp [qPochhammer_eq_zero hq (NeZero.pos N) h']

/-- **The values of a closure of the word of `7₇`.** -/
theorem kashaevValue_eq_sum {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) :
    kashaevValue L₀.toSphere N = conj (∑ k ∈ sumData.indices N, sumData.summand N k) := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  have h4 : (-halfRoot N) ^ (4 : ℤ) = root N ^ (2 : ℤ) := by
    have h1 := root_zpow_eq_phaseFactor (N := N) 1
    simp only [phaseFactor, zpow_ofNat, pow_zero, pow_one, one_mul, mul_one] at h1
    rw [zpow_ofNat, zpow_ofNat, h1]
    ring
  rw [kashaevValue_eq_conj_openSum (n := 3) hw (Knot.Link.IsotopicB.refl _),
    openSum_word_eq_sum_indices,
    show ((3 : ℕ) : ℤ) - YangBaxter.wordExponent word = 4 from rfl, h4, ← mul_assoc,
    ← zpow_add₀ hq0, show (2 : ℤ) + -2 = 0 from rfl, zpow_zero, one_mul]

end VolumeConjecture.Expansion.SevenSeven

end
