/-
The open sum of a braid word of 7₆.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Reduction

/-!
# Kashaev's sum of a braid word of the knot `7₆`

The word `σ₁⁻² σ₂ σ₁⁻¹ σ₃⁻¹ σ₂ σ₃⁻¹` on four strands closes to `7₆`.  A configuration of its
closed strands and jumps with nonzero weight is fixed by eight residues; two of the crossings
sum by the q-binomial theorem and one by the summation of a positive crossing, which leaves the
sum of the jumps at two labels.

## Main definitions

* `VolumeConjecture.Expansion.SevenSix.tableWord`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenSix.openSum_tableWord`: its sum, by the jumps at two labels.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenSix

variable {N : ℕ} [NeZero N]

/-- The word `σ₁⁻² σ₂ σ₁⁻¹ σ₃⁻¹ σ₂ σ₃⁻¹` of the table. -/
def tableWord : List (Fin (4 - 1) × Bool) :=
  List.replicate 2 (0, false) ++ [(1, true), (0, false), (2, false), (1, true), (2, false)]

/-- The residues and jumps that the closed word forces, in integers. -/
theorem forced_jumps {n b₀ B u C₃ B₃ D₃ C₄ B₄ D₄ C₅ B₅ D₅ C₆ B₆ D₆ C₇ B₇ D₇ C : ℤ}
    (hb : 0 ≤ b₀) (hbn : b₀ < n) (hB : 0 ≤ B) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hC₃ : 0 ≤ C₃) (hB₃ : 0 ≤ B₃) (hD₃ : 0 ≤ D₃) (hC₄ : 0 ≤ C₄) (hB₄ : 0 ≤ B₄) (hD₄ : 0 ≤ D₄)
    (hC₅ : 0 ≤ C₅) (hB₅ : 0 ≤ B₅) (hD₅ : 0 ≤ D₅) (hC₆ : 0 ≤ C₆) (hB₆ : 0 ≤ B₆) (hD₆ : 0 ≤ D₆)
    (hC₇ : 0 ≤ C₇) (hB₇ : 0 ≤ B₇) (hD₇ : 0 ≤ D₇)
    (h : C + B + u < n) (h₃ : C₃ + B₃ + D₃ < n) (h₄ : C₄ + B₄ + D₄ < n) (h₅ : C₅ + B₅ + D₅ < n)
    (h₆ : C₆ + B₆ + D₆ < n) (h₇ : C₇ + B₇ + D₇ < n)
    (e : C + b₀ = 0 ∨ C + b₀ = n)
    (e₁ : B₃ + B₆ - u - D₄ - 1 = 0 ∨ B₃ + B₆ - u - D₄ - 1 = n ∨ B₃ + B₆ - u - D₄ - 1 = -n)
    (e₄ : C₄ - B + b₀ - u + B₃ = 0 ∨ C₄ - B + b₀ - u + B₃ = n ∨ C₄ - B + b₀ - u + B₃ = -n ∨
      C₄ - B + b₀ - u + B₃ = 2 * n)
    (e₂ : D₆ + D₃ + 1 - B₅ - B₇ = 0 ∨ D₆ + D₃ + 1 - B₅ - B₇ = n ∨
      D₆ + D₃ + 1 - B₅ - B₇ = -n ∨ D₆ + D₃ + 1 - B₅ - B₇ = 2 * n)
    (e₆ : C₆ + B₆ + B₅ - 1 - u - C₃ - D₃ = 0 ∨ C₆ + B₆ + B₅ - 1 - u - C₃ - D₃ = n ∨
      C₆ + B₆ + B₅ - 1 - u - C₃ - D₃ = -n ∨ C₆ + B₆ + B₅ - 1 - u - C₃ - D₃ = 2 * n)
    (e₃ : D₅ + D₇ + 1 = n)
    (e₅ : C₇ - C₅ + B₇ - 1 - D₅ - D₃ = 0 ∨ C₇ - C₅ + B₇ - 1 - D₅ - D₃ = n ∨
      C₇ - C₅ + B₇ - 1 - D₅ - D₃ = -n ∨ C₇ - C₅ + B₇ - 1 - D₅ - D₃ = 2 * n) :
    b₀ = 0 ∧ B = 0 ∧ B₄ = 0 ∧ B₆ = 0 ∧ C₇ + B₇ ≤ D₅ ∧ D₃ + D₅ < n + C₇ + B₇ ∧
      B₅ + B₇ + C₇ ≤ D₃ ∧ n + B₅ ≤ u + C₃ + D₃ + 1 ∧ u + C₃ + B₇ < n := by
  have i7 : C₇ + B₇ ≤ D₅ := by omega
  have i5 : C₅ + D₃ + D₅ + 1 = n + C₇ + B₇ := by omega
  have i5' : B₅ + B₇ + C₇ ≤ D₃ := by omega
  have i2 : D₆ + D₃ + 1 = n + B₅ + B₇ := by omega
  have i6 : C₆ + B₆ + B₅ + n = 1 + u + C₃ + D₃ := by omega
  have i6' : B₆ + B₃ ≤ u := by omega
  have i1 : D₄ + 1 + u = n + B₃ + B₆ := by omega
  have iB : B = 0 := by omega
  have ib : b₀ = 0 := by omega
  omega

/-- The range of a configuration of the closed word. -/
theorem forced_config {b : Fin 3 → Fin N} {j j₃ j₄ j₅ j₆ j₇ : Fin N × Fin N}
    (h : ((0 - b 0 : Fin N) : ℕ) + j.1 + j.2 < N)
    (h₃ : ((b 0 - j.2 - b 1 : Fin N) : ℕ) + j₃.1 + j₃.2 < N)
    (h₄ : ((0 + j.1 - (b 0 - j.2 + j₃.1) : Fin N) : ℕ) + j₄.1 + j₄.2 < N)
    (h₅ : ((b 1 - j₃.2 - b 2 : Fin N) : ℕ) + j₅.1 + j₅.2 < N)
    (h₆ : ((b 0 - j.2 + j₃.1 - j₄.2 - (b 1 - j₃.2 + j₅.1) : Fin N) : ℕ) + j₆.1 + j₆.2 < N)
    (h₇ : ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℕ) + j₇.1 + j₇.2 < N)
    (t₁ : b 0 - j.2 + j₃.1 - j₄.2 + j₆.1 = b 0 + 1)
    (t₂ : b 1 - j₃.2 + j₅.1 - j₆.2 + j₇.1 = b 1 + 1)
    (t₃ : b 2 - j₅.2 - j₇.2 = b 2 + 1) :
    b 0 = 0 ∧ j.1 = 0 ∧ j₄.1 = 0 ∧ j₆.1 = 0 ∧
      ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℕ) + j₇.1 ≤ j₅.2 ∧
      (j₃.2 : ℕ) + j₅.2 <
        N + ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℕ) + j₇.1 ∧
      (j₅.1 : ℕ) + j₇.1 + ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℕ) ≤ j₃.2 ∧
      N + (j₅.1 : ℕ) ≤ j.2 + ((b 0 - j.2 - b 1 : Fin N) : ℕ) + j₃.2 + 1 ∧
      (j.2 : ℕ) + ((b 0 - j.2 - b 1 : Fin N) : ℕ) + j₇.1 < N := by
  have hn : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (N : ℤ) ∣ ((1 : Fin N) : ℤ) - 1 := by
    refine ⟨-(((1 : ℕ) / N : ℕ) : ℤ), ?_⟩
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div 1 N)
    rw [Fin.val_one']
    push_cast at h ⊢
    linear_combination h
  obtain ⟨o, ho⟩ := hN1
  obtain ⟨g, hg⟩ := dvd_val_neg (b 0)
  obtain ⟨p, hp⟩ := dvd_val_sub (b 0) j.2
  obtain ⟨g₃, hg₃⟩ := dvd_val_sub (b 0 - j.2) (b 1)
  obtain ⟨p', hp'⟩ := dvd_val_add (b 0 - j.2) j₃.1
  obtain ⟨g₄, hg₄⟩ := dvd_val_sub j.1 (b 0 - j.2 + j₃.1)
  obtain ⟨r, hr⟩ := dvd_val_sub (b 1) j₃.2
  obtain ⟨g₅, hg₅⟩ := dvd_val_sub (b 1 - j₃.2) (b 2)
  obtain ⟨r', hr'⟩ := dvd_val_add (b 1 - j₃.2) j₅.1
  obtain ⟨p'', hp''⟩ := dvd_val_sub (b 0 - j.2 + j₃.1) j₄.2
  obtain ⟨g₆, hg₆⟩ := dvd_val_sub (b 0 - j.2 + j₃.1 - j₄.2) (b 1 - j₃.2 + j₅.1)
  obtain ⟨r'', hr''⟩ := dvd_val_sub (b 1 - j₃.2 + j₅.1) j₆.2
  obtain ⟨w, hw⟩ := dvd_val_sub (b 2) j₅.2
  obtain ⟨g₇, hg₇⟩ := dvd_val_sub (b 1 - j₃.2 + j₅.1 - j₆.2) (b 2 - j₅.2)
  obtain ⟨s₁, hs₁⟩ := dvd_val_add (b 0 - j.2 + j₃.1 - j₄.2) j₆.1
  obtain ⟨s₁', hs₁'⟩ := dvd_val_add (b 0) 1
  obtain ⟨s₂, hs₂⟩ := dvd_val_add (b 1 - j₃.2 + j₅.1 - j₆.2) j₇.1
  obtain ⟨s₂', hs₂'⟩ := dvd_val_add (b 1) 1
  obtain ⟨s₃, hs₃⟩ := dvd_val_sub (b 2 - j₅.2) j₇.2
  obtain ⟨s₃', hs₃'⟩ := dvd_val_add (b 2) 1
  simp only [zero_add, zero_sub] at h h₄
  rw [t₁] at hs₁
  rw [t₂] at hs₂
  rw [t₃] at hs₃
  have := (b 0).isLt
  have := j.2.isLt
  have := j₄.2.isLt
  have := j₃.2.isLt
  have := j₇.1.isLt
  have := j₅.2.isLt
  have := j₆.2.isLt
  have := j₇.2.isLt
  have e := eq_or_of_dvd (x := ((-b 0 : Fin N) : ℤ) + (b 0 : ℕ))
    ⟨g, by linear_combination hg⟩ hn (by omega) (by omega)
  have e₁ := eq_or_of_dvd
    (x := ((j₃.1 : ℕ) : ℤ) + (j₆.1 : ℕ) - (j.2 : ℕ) - (j₄.2 : ℕ) - 1)
    ⟨-p - p' - p'' - s₁ + s₁' + o, by linear_combination -hp - hp' - hp'' - hs₁ + hs₁' + ho⟩
    hn (by omega) (by omega)
  have e₄ := eq_or_of_dvd
    (x := ((j.1 - (b 0 - j.2 + j₃.1) : Fin N) : ℤ) - (j.1 : ℕ) + (b 0 : ℕ) - (j.2 : ℕ) +
      (j₃.1 : ℕ)) ⟨g₄ - p - p', by linear_combination hg₄ - hp - hp'⟩ hn (by omega) (by omega)
  have e₂ := eq_or_of_dvd
    (x := ((j₆.2 : ℕ) : ℤ) + (j₃.2 : ℕ) + 1 - (j₅.1 : ℕ) - (j₇.1 : ℕ))
    ⟨r + r' + r'' + s₂ - s₂' - o, by linear_combination hr + hr' + hr'' + hs₂ - hs₂' - ho⟩
    hn (by omega) (by omega)
  have e₆ := eq_or_of_dvd
    (x := ((b 0 - j.2 + j₃.1 - j₄.2 - (b 1 - j₃.2 + j₅.1) : Fin N) : ℤ) + (j₆.1 : ℕ) +
      (j₅.1 : ℕ) - 1 - (j.2 : ℕ) - ((b 0 - j.2 - b 1 : Fin N) : ℕ) - (j₃.2 : ℕ))
    ⟨g₆ - r - r' - s₁ + s₁' + o - g₃ - p, by
      linear_combination hg₆ - hr - hr' - hs₁ + hs₁' + ho - hg₃ - hp⟩
    hn (by omega) (by omega)
  have e₃ := eq_or_of_dvd (x := ((j₅.2 : ℕ) : ℤ) + (j₇.2 : ℕ) + 1)
    ⟨w + s₃ - s₃' - o, by linear_combination hw + hs₃ - hs₃' - ho⟩ hn (by omega) (by omega)
  have e₅ := eq_or_of_dvd
    (x := ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℤ) -
      ((b 1 - j₃.2 - b 2 : Fin N) : ℕ) + (j₇.1 : ℕ) - 1 - (j₅.2 : ℕ) - (j₃.2 : ℕ))
    ⟨g₇ - w - s₂ + s₂' + o - g₅ - r, by
      linear_combination hg₇ - hw - hs₂ + hs₂' + ho - hg₅ - hr⟩
    hn (by omega) (by omega)
  clear ho hg hp hg₃ hp' hg₄ hr hg₅ hr' hp'' hg₆ hr'' hw hg₇ hs₁ hs₁' hs₂ hs₂' hs₃ hs₃'
    t₁ t₂ t₃
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := forced_jumps (n := (N : ℤ))
    (b₀ := (b 0 : ℕ)) (B := (j.1 : ℕ)) (u := (j.2 : ℕ)) (C := ((-b 0 : Fin N) : ℕ))
    (C₃ := ((b 0 - j.2 - b 1 : Fin N) : ℕ)) (B₃ := (j₃.1 : ℕ)) (D₃ := (j₃.2 : ℕ))
    (C₄ := ((j.1 - (b 0 - j.2 + j₃.1) : Fin N) : ℕ)) (B₄ := (j₄.1 : ℕ)) (D₄ := (j₄.2 : ℕ))
    (C₅ := ((b 1 - j₃.2 - b 2 : Fin N) : ℕ)) (B₅ := (j₅.1 : ℕ)) (D₅ := (j₅.2 : ℕ))
    (C₆ := ((b 0 - j.2 + j₃.1 - j₄.2 - (b 1 - j₃.2 + j₅.1) : Fin N) : ℕ))
    (B₆ := (j₆.1 : ℕ)) (D₆ := (j₆.2 : ℕ))
    (C₇ := ((b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2) : Fin N) : ℕ))
    (B₇ := (j₇.1 : ℕ)) (D₇ := (j₇.2 : ℕ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, by omega, by omega, by omega, by omega,
    by omega⟩ <;>
    · rw [Fin.val_zero]
      omega

/-- The symbols and the sign with the triangular power at complementary indices. -/
theorem neg_one_pow_mul_root_pow_reflect {n : ℕ} (hn : n < N) :
    (-1 : ℂ) ^ (N - 1 - n) * root N ^ (N - 1 - n + 1).choose 2 =
      (-1) ^ n * root N ^ (n + 1).choose 2 := by
  have h := qPochhammer_reflect (N := N) hn
  have h' := qPochhammer_reflect (N := N) (show N - 1 - n < N by omega)
  rw [show N - 1 - (N - 1 - n) = n by omega, mul_comm, h] at h'
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)) h').symm

/-- The two crossings of the last two strands sum by the q-binomial theorem. -/
theorem sum_kashaevWeight_false_pair {m C B B' : ℕ} (h : m + C + B + B' < N) :
    ∑ g ∈ range (m + 1), kashaevWeight N false (m - g) B' (C + B + g) *
        kashaevWeight N false C B (N - 1 - (C + B + g)) =
      N * ((-1) ^ (B' + C) *
          root N ^ ((-2 : ℤ) + (B'.choose 2 : ℕ) + (B.choose 2 : ℕ) + ((C + B + 1).choose 2 : ℕ))) *
        qPochhammer (root N) (C + B + m) /
          (qPochhammer (root N) (N - 1 - (C + B + m + B')) * qPochhammer (root N) B' *
            qPochhammer (root N) C * qPochhammer (root N) B * qPochhammer (root N) (C + B) *
            qPochhammer (root N) m) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hP : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n => Canon.Kashaev.qPochhammer_ne_zero hq
  have hterm : ∀ g ∈ range (m + 1), kashaevWeight N false (m - g) B' (C + B + g) *
        kashaevWeight N false C B (N - 1 - (C + B + g)) =
      N * ((-1) ^ (B' + C) *
          root N ^ ((-2 : ℤ) + (B'.choose 2 : ℕ) + (B.choose 2 : ℕ) + ((C + B + 1).choose 2 : ℕ))) /
          (qPochhammer (root N) (N - 1 - (C + B + m + B')) * qPochhammer (root N) B' *
            qPochhammer (root N) C * qPochhammer (root N) B) *
        ((-1) ^ g * root N ^ g.choose 2 * (root N ^ (C + B + 1)) ^ g /
          (qPochhammer (root N) g * qPochhammer (root N) (m - g))) := by
    intro g hg
    rw [mem_range] at hg
    have hg' : C + B + g < N := by omega
    have href := qPochhammer_reflect (N := N) hg'
    have hneg : ((-1 : ℂ) ^ (C + B + g)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [kashaevWeight, if_pos (by omega), kashaevWeight, if_pos (by omega),
      show N - 1 - (m - g) - B' - (C + B + g) = N - 1 - (C + B + m + B') by omega,
      show N - 1 - C - B - (N - 1 - (C + B + g)) = g by omega]
    have hsign : (-1 : ℂ) ^ (B' + (C + B + g)) * (-1) ^ B = (-1) ^ (B' + C) * (-1) ^ g := by
      rw [← pow_add, ← pow_add, show B' + (C + B + g) + B = B' + C + g + 2 * B by ring,
        pow_add _ _ (2 * B), pow_mul]
      simp
    have hpow : root N ^ (crossingExponent false ((m - g : ℕ) : ℤ) (B' : ℤ)
          ((C + B + g : ℕ) : ℤ) + ((B' + 1).choose 2 : ℕ) + ((C + B + g + 1).choose 2 : ℕ)) *
        root N ^ ((-1 : ℤ) - B + ((B + 1).choose 2 : ℕ)) =
        root N ^ ((-2 : ℤ) + (B'.choose 2 : ℕ) + (B.choose 2 : ℕ) + ((C + B + 1).choose 2 : ℕ)) *
          (root N ^ g.choose 2 * (root N ^ (C + B + 1)) ^ g) := by
      rw [← pow_mul]
      simp only [crossingExponent, cond_false, ← zpow_natCast (root N), ← zpow_add₀ hq0]
      congr 1
      rw [choose_two_runs (C + B) g, choose_two_succ g, choose_two_succ B', choose_two_succ B]
      push_cast
      ring
    have hlast : (-1 : ℂ) ^ (B + (N - 1 - (C + B + g))) *
        root N ^ (crossingExponent false (C : ℤ) (B : ℤ) ((N - 1 - (C + B + g) : ℕ) : ℤ) +
          ((B + 1).choose 2 : ℕ) + ((N - 1 - (C + B + g) + 1).choose 2 : ℕ)) =
        (-1) ^ B * root N ^ ((-1 : ℤ) - B + ((B + 1).choose 2 : ℕ)) *
          ((-1) ^ (C + B + g) * root N ^ (C + B + g + 1).choose 2) := by
      rw [← neg_one_pow_mul_root_pow_reflect hg']
      simp only [crossingExponent, cond_false]
      rw [zpow_add₀ hq0 _ ((_ : ℕ) : ℤ), zpow_natCast, pow_add (-1 : ℂ)]
      ring
    rw [mul_comm] at href
    rw [hlast, div_mul_div_comm]
    have hS : (-1 : ℂ) ^ (C + B + g) * root N ^ (C + B + g + 1).choose 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    set S := (-1 : ℂ) ^ (C + B + g) * root N ^ (C + B + g + 1).choose 2
    calc _ = (N : ℂ) * ((-1) ^ (B' + (C + B + g)) * (-1) ^ B *
          (root N ^ (crossingExponent false ((m - g : ℕ) : ℤ) (B' : ℤ)
            ((C + B + g : ℕ) : ℤ) + ((B' + 1).choose 2 : ℕ) + ((C + B + g + 1).choose 2 : ℕ)) *
          root N ^ ((-1 : ℤ) - B + ((B + 1).choose 2 : ℕ)))) /
          (qPochhammer (root N) (N - 1 - (C + B + m + B')) * qPochhammer (root N) B' *
            qPochhammer (root N) C * qPochhammer (root N) B *
            (qPochhammer (root N) g * qPochhammer (root N) (m - g))) *
          ((N * S) / (qPochhammer (root N) (C + B + g) *
            qPochhammer (root N) (N - 1 - (C + B + g)))) := by ring
      _ = _ := by
        rw [href, div_self (mul_ne_zero hN hS), mul_one, hsign, hpow]
        ring
  have hbin := sum_div_qPochhammer_eq_prod hq (show m < N by omega) (root N ^ (C + B + 1))
  have hprod := (qPochhammer_mul_prod (root N) (C + B) m).symm
  have hKB := hP _ (show C + B < N by omega)
  rw [sum_congr rfl hterm, ← mul_sum, hbin, hprod]
  field_simp

/-- Four strands in coordinates. -/
theorem cons_zero_four_eq (b : Fin 3 → Fin N) :
    (Fin.cons 0 b : Fin 4 → Fin N) = ![0, b 0, b 1, b 2] := by
  funext i
  fin_cases i <;> rfl

/-- The sum of the closed word over all jumps. -/
theorem openSum_tableWord_eq_sum :
    openSum (n := 3) N tableWord =
      ∑ x : (Fin 3 → Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) ×
          (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N),
        chainSum false 2 (0 - x.1 0 : Fin N) x.2.1 *
          (kashaevWeight N true (x.1 0 - x.2.1.2 - x.1 1 : Fin N) x.2.2.1.1 x.2.2.1.2 *
            (kashaevWeight N false
                (0 + x.2.1.1 - (x.1 0 - x.2.1.2 + x.2.2.1.1) : Fin N) x.2.2.2.1.1 x.2.2.2.1.2 *
              (kashaevWeight N false (x.1 1 - x.2.2.1.2 - x.1 2 : Fin N)
                  x.2.2.2.2.1.1 x.2.2.2.2.1.2 *
                (kashaevWeight N true
                    (x.1 0 - x.2.1.2 + x.2.2.1.1 - x.2.2.2.1.2 -
                      (x.1 1 - x.2.2.1.2 + x.2.2.2.2.1.1) : Fin N)
                    x.2.2.2.2.2.1.1 x.2.2.2.2.2.1.2 *
                  (kashaevWeight N false
                      (x.1 1 - x.2.2.1.2 + x.2.2.2.2.1.1 - x.2.2.2.2.2.1.2 -
                        (x.1 2 - x.2.2.2.2.1.2) : Fin N)
                      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 *
                    if 0 + x.2.1.1 + x.2.2.2.1.1 = 0 ∧
                      x.1 0 - x.2.1.2 + x.2.2.1.1 - x.2.2.2.1.2 + x.2.2.2.2.2.1.1 = x.1 0 + 1 ∧
                      x.1 1 - x.2.2.1.2 + x.2.2.2.2.1.1 - x.2.2.2.2.2.1.2 +
                          x.2.2.2.2.2.2.1 = x.1 1 + 1 ∧
                      x.1 2 - x.2.2.2.2.1.2 - x.2.2.2.2.2.2.2 = x.1 2 + 1
                    then (1 : ℂ) else 0))))) := by
  have e2 : ∀ (s : Bool) (j : Fin N × Fin N) (x y z w : Fin N),
      nextLabels (m := 4) (2, s) j ![x, y, z, w] = ![x, y, z + j.1, w - j.2] :=
    fun s j x y z w => by
      funext i
      fin_cases i <;> simp [nextLabels]
  have e1 : ∀ (s : Bool) (j : Fin N × Fin N) (x y z w : Fin N),
      nextLabels (m := 4) (1, s) j ![x, y, z, w] = ![x, y + j.1, z - j.2, w] :=
    fun s j x y z w => by
      funext i
      fin_cases i <;> simp [nextLabels]
  have e0 : ∀ (s : Bool) (j : Fin N × Fin N) (x y z w : Fin N),
      nextLabels (m := 4) (0, s) j ![x, y, z, w] = ![x + j.1, y - j.2, z, w] :=
    fun s j x y z w => by
      funext i
      fin_cases i <;> simp [nextLabels]
  simp only [openSum, tableWord, jumpSum_replicate_append, cons_zero_four_eq, e0, e1, e2, jumpSum,
    letterWeight]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← mul_sum]
  refine congrArg _ ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← mul_sum]
  refine congrArg _ ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← mul_sum]
  refine congrArg _ ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← mul_sum]
  refine congrArg _ ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← mul_sum]
  refine congrArg _ ?_
  refine sum_congr rfl fun _ _ => congrArg _ ?_
  simp only [Fin.forall_fin_succ, funext_iff, IsEmpty.forall_iff, and_true]
  rfl

/-- The parameters `(u, C₃, B₃, D₃, B₅, D₅, B₇, C₇)` of the configurations of the closed word. -/
def openParams (N : ℕ) :
    Finset (Fin N × Fin N × Fin N × Fin N × Fin N × Fin N × Fin N × Fin N) :=
  univ.filter fun p => (p.2.1 : ℕ) + p.2.2.1 + p.2.2.2.1 < N ∧
    (p.2.2.2.2.2.2.2 : ℕ) + p.2.2.2.2.2.2.1 ≤ p.2.2.2.2.2.1 ∧
    (p.2.2.2.1 : ℕ) + p.2.2.2.2.2.1 < N + p.2.2.2.2.2.2.2 + p.2.2.2.2.2.2.1 ∧
    (p.2.2.2.2.1 : ℕ) + p.2.2.2.2.2.2.1 + p.2.2.2.2.2.2.2 ≤ p.2.2.2.1 ∧
    N + (p.2.2.2.2.1 : ℕ) ≤ p.1 + p.2.1 + p.2.2.2.1 + 1 ∧
    (p.1 : ℕ) + p.2.1 + p.2.2.2.2.2.2.1 < N

/-- The labels and jumps of a configuration. -/
def config (p : Fin N × Fin N × Fin N × Fin N × Fin N × Fin N × Fin N × Fin N) :
    (Fin 3 → Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) ×
      (Fin N × Fin N) × (Fin N × Fin N) :=
  (![0, -p.1 - p.2.1, -p.1 - p.2.1 + 1 - p.2.2.2.2.2.2.1 + p.2.2.2.2.2.1 - p.2.2.2.2.2.2.2],
    (0, p.1), (p.2.2.1, p.2.2.2.1), (0, p.2.2.1 - p.1 - 1), (p.2.2.2.2.1, p.2.2.2.2.2.1),
    (0, p.2.2.2.2.1 + p.2.2.2.2.2.2.1 - p.2.2.2.1 - 1), (p.2.2.2.2.2.2.1, -1 - p.2.2.2.2.2.1))

/-- The summand of a configuration. -/
def configTerm (u C₃ B₃ D₃ B₅ D₅ B₇ C₇ : ℕ) : ℂ :=
  chainZero N false 2 0 u * (kashaevWeight N true C₃ B₃ D₃ * (root N)⁻¹) *
    (kashaevWeight N false (N + C₇ + B₇ - 1 - D₃ - D₅) B₅ D₅ *
      kashaevWeight N false C₇ B₇ (N - 1 - D₅) *
      kashaevWeight N true (u + C₃ + D₃ + 1 - N - B₅) 0 (N - 1 - (D₃ - B₅ - B₇)))

/-- The sum of the closed word over the parameters. -/
theorem openSum_tableWord_eq_sum_params :
    openSum (n := 3) N tableWord = ∑ p ∈ openParams N,
      configTerm (N := N) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2 := by
  rw [openSum_tableWord_eq_sum]
  refine (Finset.sum_of_injOn config
    ?_ (fun p _ => mem_univ _) (fun x _ hx => ?_) fun p hp => ?_).symm
  · rintro ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ _ ⟨u', C₃', B₃', D₃', B₅', D₅', B₇', C₇'⟩ _ e
    simp only [config, Prod.mk.injEq, true_and] at e
    obtain ⟨hb, rfl, ⟨rfl, rfl⟩, -, ⟨rfl, rfl⟩, -, rfl, -⟩ := e
    have h1 := congrFun hb 1
    have h2 := congrFun hb 2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, sub_right_inj] at h1 h2
    subst h1
    simp only [sub_right_inj] at h2
    subst h2
    rfl
  · obtain ⟨b, j, j₃, j₄, j₅, j₆, j₇⟩ := x
    by_contra hne
    simp only [mul_ne_zero_iff, ne_eq, ite_eq_right_iff, not_forall] at hne
    obtain ⟨h, h3, h4, h5, h6, h7, ⟨t₀, t₁, t₂, t₃⟩, -⟩ := hne
    have r := lt_of_chainSum_ne_zero _ _ _ _ h
    have r3 := by_contra fun k => h3 (kashaevWeight_eq_zero k)
    obtain ⟨a1, a2, a3, a4, c1, c2, c3, c4, c5⟩ := forced_config r r3
      (by_contra fun k => h4 (kashaevWeight_eq_zero k))
      (by_contra fun k => h5 (kashaevWeight_eq_zero k))
      (by_contra fun k => h6 (kashaevWeight_eq_zero k))
      (by_contra fun k => h7 (kashaevWeight_eq_zero k)) t₁ t₂ t₃
    refine hx ⟨(j.2, b 0 - j.2 - b 1, j₃.1, j₃.2, j₅.1, j₅.2, j₇.1,
      b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2)),
      mem_filter.2 ⟨mem_univ _, r3, c1, c2, c3, c4, c5⟩, ?_⟩
    simp only [a1, a4, add_zero, zero_sub, zero_add] at t₁ t₂ t₃ ⊢
    have q4 : j₄.2 = j₃.1 - j.2 - 1 := by rw [← t₁]; abel
    have q6 : j₆.2 = j₅.1 + j₇.1 - j₃.2 - 1 := by
      calc j₆.2 = b 1 - j₃.2 + j₅.1 + j₇.1 - (b 1 - j₃.2 + j₅.1 - j₆.2 + j₇.1) := by abel
        _ = _ := by rw [t₂]; abel
    have q7 : j₇.2 = -1 - j₅.2 := by
      calc j₇.2 = b 2 - j₅.2 - (b 2 - j₅.2 - j₇.2) := by abel
        _ = _ := by rw [t₃]; abel
    have hb : (![0, -j.2 - (-j.2 - b 1), -j.2 - (-j.2 - b 1) + 1 - j₇.1 + j₅.2 -
        (b 1 - j₃.2 + j₅.1 - j₆.2 - (b 2 - j₅.2))] : Fin 3 → Fin N) = b := by
      funext i
      fin_cases i
      · exact a1.symm
      · simp
      · simp [q6]
        abel
    simp only [config, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial, ?_, trivial, ?_, ?_⟩ <;> first
      | exact hb
      | exact Prod.ext (by simp [a2]) rfl
      | exact Prod.ext (by simp [a3]) q4.symm
      | exact Prod.ext (by simp [a4]) q6.symm
      | exact Prod.ext rfl q7.symm
  · obtain ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ := p
    obtain ⟨-, h3, k1, k2, k3, k4, k5⟩ := mem_filter.1 hp
    simp only at h3 k1 k2 k3 k4 k5
    have hid : ∀ a : Fin N, Fin.ofNat N (a : ℕ) = a := fun a =>
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hlt : (B₅ : ℕ) + B₇ < N := by omega
    have v6 : ((B₅ + B₇ - D₃ - 1 : Fin N) : ℕ) = N - 1 - (D₃ - B₅ - B₇) := by
      rw [show (B₅ + B₇ - D₃ - 1 : Fin N) = -1 - (D₃ - (B₅ + B₇)) by abel, val_neg_one_sub,
        Fin.sub_val_of_le (by rw [Fin.le_def, val_add_of_lt hlt]; omega), val_add_of_lt hlt]
      omega
    have hu : (B₃ : ℕ) ≤ u := by omega
    have v4 : ((B₃ - u - 1 : Fin N) : ℕ) = N - 1 - (u - B₃) := by
      rw [show (B₃ - u - 1 : Fin N) = -1 - (u - B₃) by abel, val_neg_one_sub,
        Fin.sub_val_of_le (by rw [Fin.le_def]; omega)]
    have c4 : ((0 + 0 - (0 - u + B₃) : Fin N) : ℕ) = N - 1 - (N - 1 - (u - B₃)) := by
      rw [show (0 + 0 - (0 - u + B₃) : Fin N) = u - B₃ by abel,
        Fin.sub_val_of_le (by rw [Fin.le_def]; omega)]
      omega
    have hl : (C₇ : ℕ) + B₇ < N := by omega
    have c5' : ((-1 - (D₃ + (D₅ - (C₇ + B₇))) : Fin N) : ℕ) = N + C₇ + B₇ - 1 - D₃ - D₅ := by
      have e : ((D₅ - (C₇ + B₇) : Fin N) : ℕ) = D₅ - (C₇ + B₇) := by
        rw [Fin.sub_val_of_le (by rw [Fin.le_def, val_add_of_lt hl]; omega), val_add_of_lt hl]
      rw [val_neg_one_sub, val_add_of_lt (by omega), e]
      omega
    have c6 : ((0 - u + B₃ - (B₃ - u - 1) - (-u - C₃ - D₃ + B₅) : Fin N) : ℕ) =
        u + C₃ + D₃ + 1 - N - B₅ := by
      have e3 : ((-1 - (C₃ + D₃) : Fin N) : ℕ) = N - 1 - (C₃ + D₃) := by
        rw [val_neg_one_sub, val_add_of_lt (by omega)]
      rw [show (0 - u + B₃ - (B₃ - u - 1) - (-u - C₃ - D₃ + B₅) : Fin N) =
          u - ((-1 - (C₃ + D₃)) + B₅) by abel,
        Fin.sub_val_of_le (by rw [Fin.le_def, val_add_of_lt (by omega), e3]; omega),
        val_add_of_lt (by omega), e3]
      omega
    rw [if_pos]
    swap
    · simp only [config, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨add_zero _, ?_, ?_, ?_⟩ <;> abel
    simp only [config, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_one,
      show (0 - u - (-u - C₃) : Fin N) = C₃ by abel, c4,
      show (-u - C₃ - D₃ - (-u - C₃ + 1 - B₇ + D₅ - C₇) : Fin N) =
        -1 - (D₃ + (D₅ - (C₇ + B₇))) by abel, c5', c6,
      show (-u - C₃ - D₃ + B₅ - (B₅ + B₇ - D₃ - 1) - (-u - C₃ + 1 - B₇ + D₅ - C₇ - D₅) : Fin N) =
        C₇ by abel,
      v4, v6, val_neg_one_sub, Fin.val_zero,
      kashaevWeight_false_last (show N - 1 - (u - B₃ : ℕ) < N by omega), configTerm, chainZero,
      hid, show (0 - 0 : Fin N) = Fin.ofNat N 0 by rw [sub_zero]; exact (hid 0).symm]
    ring

/-- The configurations of given labels sum to a jump term. -/
theorem sum_configTerm {b d e h E B : ℕ} (he : e < N - (b + d)) (hh : h ≤ d) (hE : E ≤ b + h)
    (hB : B ≤ d - h) :
    ∑ g ∈ range (N - 1 - (d + e + b) + (d - h - B) + 1),
      ∑ j ∈ range (N - 1 - (d + e + b) + 1),
        configTerm (N := N) (N - 1 - d) (d - h - B) j
          (N - 1 - (N - 1 - (d + e + b) + (d - h - B))) e (b + h - E + B + g) B (b + h - E) =
      (N : ℂ) ^ 3 * root N ^ (-4 : ℤ) *
        ((-1) ^ (e + (d - h)) *
          root N ^ ((e + 1).choose 2 + (d - h - B + 1).choose 2 + (B + 1).choose 2) /
          root N ^ ((e + E) * (B + (b + h - E)) + b * h) * qPochhammer (root N) (b + h) /
          (qPochhammer (root N) e * qPochhammer (root N) (e + E) *
            qPochhammer (root N) (d - h - B) * qPochhammer (root N) (B + (b + h - E)) *
            qPochhammer (root N) E * qPochhammer (root N) (b + h - E) * qPochhammer (root N) B *
            qPochhammer (root N) h) /
          (qPochhammer (root N) b * qPochhammer (root N) d)) := by
  obtain ⟨C, hC⟩ : ∃ C, b + h = E + C := ⟨b + h - E, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, d = h + B + x := ⟨d - h - B, by omega⟩
  rw [show d - h - B = x by omega, show b + h - E = C by omega]
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  set M := N - 1 - (d + e + b) with hM
  have hterm : ∀ g ∈ range (M + x + 1), ∀ j ∈ range (M + 1),
      configTerm (N := N) (N - 1 - d) x j (N - 1 - (M + x)) e (C + B + g) B C =
        chainZero N false 2 0 (N - 1 - d) *
          (kashaevWeight N true x j (N - 1 - (M + x)) * (root N)⁻¹) *
          (kashaevWeight N false (M + x - g) e (C + B + g) *
            kashaevWeight N false C B (N - 1 - (C + B + g)) *
            kashaevWeight N true b 0 (N - 1 - (b + h))) := by
    intro g hg j hj
    rw [mem_range] at hg hj
    rw [configTerm, show N + C + B - 1 - (N - 1 - (M + x)) - (C + B + g) = M + x - g by omega,
      show N - 1 - d + x + (N - 1 - (M + x)) + 1 - N - e = b by omega,
      show N - 1 - (M + x) - e - B = b + h by omega]
  rw [sum_congr rfl fun g hg => sum_congr rfl (hterm g hg)]
  simp only [← mul_sum, ← sum_mul]
  have hM1 := neg_one_pow_mul_root_pow_reflect (N := N) (show d + e + b < N by omega)
  rw [← hM] at hM1
  have h6 : kashaevWeight N true b 0 (N - 1 - (b + h)) =
      root N ^ ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) + b * (b + ((N - 1 - (b + h) : ℕ) : ℤ))) *
        qPochhammer (root N) (b + h) / (qPochhammer (root N) h * qPochhammer (root N) b) := by
    have hr := qPochhammer_reflect (N := N) (show b + h < N by omega)
    have h1 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - (b + h) < N by omega)
    have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show h < N by omega)
    have h3 := Canon.Kashaev.qPochhammer_ne_zero hq (show b < N by omega)
    rw [kashaevWeight, if_pos (by omega), show N - 1 - b - 0 - (N - 1 - (b + h)) = h by omega]
    simp only [crossingExponent, cond_true, Nat.cast_zero, add_zero, zero_add, qPochhammer,
      prod_range_zero, mul_one, Nat.choose_succ_self]
    simp only [qPochhammer] at hr h1 h2 h3
    rw [zpow_add₀ hq0 _ ((_ : ℕ) : ℤ), zpow_natCast]
    have hn := neg_one_pow_mul_root_pow_reflect (N := N) (show b + h < N by omega)
    set G := root N ^ ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) +
      b * (b + ((N - 1 - (b + h) : ℕ) : ℤ)))
    field_simp
    linear_combination (N : ℂ) * G * hn - G * hr
  have hS := qPochhammer_reflect (N := N) (show e + E < N by omega)
  have p1 := Canon.Kashaev.qPochhammer_ne_zero hq (show M + x < N by omega)
  have p2 := Canon.Kashaev.qPochhammer_ne_zero hq (show e + E < N by omega)
  have hphase : root N ^ (-2 : ℤ) *
      ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + x)) - ((M + 1).choose 2 : ℕ))) *
      ((-1) ^ (e + C) * root N ^ ((-2 : ℤ) + (e.choose 2 : ℕ) + (B.choose 2 : ℕ) +
        ((C + B + 1).choose 2 : ℕ))) * ((-1) ^ (e + E) * root N ^ (e + E + 1).choose 2) *
      root N ^ ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) +
        b * (b + ((N - 1 - (b + h) : ℕ) : ℤ))) =
      root N ^ (-4 : ℤ) * ((-1) ^ (e + (d - h)) *
        root N ^ ((e + 1).choose 2 + (x + 1).choose 2 + (B + 1).choose 2) /
        root N ^ ((e + E) * (B + C) + b * h)) := by
    have hneg : ∀ n : ℕ, ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := fun n => by rw [← inv_pow, inv_neg, inv_one]
    have hM2 : (-1 : ℂ) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + x)) - ((M + 1).choose 2 : ℕ)) =
        (-1) ^ (d + e + b) *
          root N ^ (-((1 + (M : ℤ)) * (1 + x)) - ((d + e + b + 1).choose 2 : ℕ)) := by
      simp only [zpow_sub₀ hq0, zpow_natCast]
      calc _ = root N ^ (-((1 + (M : ℤ)) * (1 + x))) *
            ((-1) ^ M * root N ^ (M + 1).choose 2)⁻¹ := by rw [mul_inv, hneg]; ring
        _ = _ := by rw [hM1, mul_inv, hneg]; ring
    have hsign : (-1 : ℂ) ^ (d + e + b) * (-1) ^ (e + C) * (-1) ^ (e + E) =
        (-1) ^ (e + (d - h)) := by
      rw [← pow_add, ← pow_add,
        show d + e + b + (e + C) + (e + E) = e + (d - h) + 2 * (e + b + h) by omega,
        pow_add _ _ (2 * (e + b + h)), pow_mul]
      simp
    have hexp : root N ^ ((-2 : ℤ) + (-((1 + (M : ℤ)) * (1 + x)) -
          ((d + e + b + 1).choose 2 : ℕ)) + ((-2 : ℤ) + (e.choose 2 : ℕ) + (B.choose 2 : ℕ) +
          ((C + B + 1).choose 2 : ℕ)) + ((e + E + 1).choose 2 : ℕ) +
          ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) +
            b * (b + ((N - 1 - (b + h) : ℕ) : ℤ)))) =
        root N ^ ((-4 : ℤ) + ((e + 1).choose 2 + (x + 1).choose 2 + (B + 1).choose 2 : ℕ) -
          ((e + E) * (B + C) + b * h : ℕ)) := by
      refine Canon.Kashaev.zpow_eq_zpow hq ⟨(b : ℤ) - x, ?_⟩
      rw [show d + e + b = C + B + (e + E) + x by omega, choose_two_runs (C + B + (e + E)) x,
        choose_two_runs (C + B) (e + E), choose_two_succ e, choose_two_succ B]
      have hT := sq_add_self x
      zify at hT hC hx
      push_cast [hM, Nat.cast_sub (show d + e + b ≤ N - 1 by omega),
        Nat.cast_sub (show b + h ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
      linear_combination hT + (1 + (x : ℤ)) * hx + (x : ℤ) * hC
    rw [hM2]
    calc _ = (-1 : ℂ) ^ (d + e + b) * (-1) ^ (e + C) * (-1) ^ (e + E) *
          root N ^ ((-2 : ℤ) + (-((1 + (M : ℤ)) * (1 + x)) - ((d + e + b + 1).choose 2 : ℕ)) +
            ((-2 : ℤ) + (e.choose 2 : ℕ) + (B.choose 2 : ℕ) + ((C + B + 1).choose 2 : ℕ)) +
            ((e + E + 1).choose 2 : ℕ) +
            ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) +
              b * (b + ((N - 1 - (b + h) : ℕ) : ℤ)))) := by
          simp only [zpow_add₀ hq0, zpow_natCast]
          ring
      _ = _ := by
          rw [hsign, hexp, zpow_sub₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
          ring
  rw [sum_mul (range (M + 1)), chainZero_false_two (show N - 1 - d < N by omega),
    show N - 1 - (N - 1 - d) = d by omega,
    sum_kashaevWeight_true (show x + M < N by omega), h6,
    sum_kashaevWeight_false_pair (show M + x + C + B + e < N by omega),
    show C + B + (M + x) = N - 1 - (e + E) by omega,
    show N - 1 - (N - 1 - (e + E) + e) = E by omega,
    show qPochhammer (root N) (N - 1 - (e + E)) =
      N * ((-1) ^ (e + E) * root N ^ (e + E + 1).choose 2) / qPochhammer (root N) (e + E) from
      eq_div_of_mul_eq p2 hS]
  calc _ = (N : ℂ) ^ 3 * (root N ^ (-2 : ℤ) *
      ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + x)) - ((M + 1).choose 2 : ℕ))) *
      ((-1) ^ (e + C) * root N ^ ((-2 : ℤ) + (e.choose 2 : ℕ) + (B.choose 2 : ℕ) +
        ((C + B + 1).choose 2 : ℕ))) * ((-1) ^ (e + E) * root N ^ (e + E + 1).choose 2) *
      root N ^ ((1 : ℤ) + b + ((N - 1 - (b + h) : ℕ) : ℤ) +
        b * (b + ((N - 1 - (b + h) : ℕ) : ℤ)))) *
        (qPochhammer (root N) (M + x) / qPochhammer (root N) (M + x)) *
        qPochhammer (root N) (b + h) /
      (qPochhammer (root N) e * qPochhammer (root N) (e + E) * qPochhammer (root N) x *
        qPochhammer (root N) (B + C) * qPochhammer (root N) E * qPochhammer (root N) C *
        qPochhammer (root N) B * qPochhammer (root N) h * qPochhammer (root N) b *
        qPochhammer (root N) d) := by rw [add_comm B C]; ring
    _ = _ := by rw [hphase, div_self p1]; ring

/-- **The sum of the word** as the sum of the jumps at two labels. -/
theorem openSum_tableWord :
    openSum (n := 3) N tableWord = (N : ℂ) ^ 3 * root N ^ (-4 : ℤ) *
      ∑ b ∈ range N, ∑ d ∈ range (N - b), jumpTotal (root N) N b d /
        (qPochhammer (root N) b * qPochhammer (root N) d) := by
  rw [openSum_tableWord_eq_sum_params]
  simp only [jumpTotal, sum_div, mul_sum]
  rw [sum_congr rfl fun b hb => sum_congr rfl fun d hd => sum_congr rfl fun e he =>
    sum_congr rfl fun h hh => sum_congr rfl fun E hE => sum_congr rfl fun B hB =>
      (sum_configTerm (mem_range.1 he) (Nat.lt_succ_iff.1 (mem_range.1 hh))
        (Nat.lt_succ_iff.1 (mem_range.1 hE)) (Nat.lt_succ_iff.1 (mem_range.1 hB))).symm]
  simp only [sum_sigma']
  refine sum_nbij'
    (fun ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ => ⟨(u : ℕ) + C₃ + D₃ + 1 - N - B₅, ⟨N - 1 - u,
      ⟨B₅, ⟨N - 1 - u - C₃ - B₇, ⟨(u : ℕ) + C₃ + D₃ + 1 - N - B₅ + (N - 1 - u - C₃ - B₇) - C₇,
        ⟨B₇, ⟨(D₅ : ℕ) - C₇ - B₇, B₃⟩⟩⟩⟩⟩⟩⟩)
    (fun ⟨b, d, e, h, E, B, g, j⟩ => (Fin.ofNat N (N - 1 - d), Fin.ofNat N (d - h - B),
      Fin.ofNat N j, Fin.ofNat N (N - 1 - (N - 1 - (d + e + b) + (d - h - B))), Fin.ofNat N e,
      Fin.ofNat N (b + h - E + B + g), Fin.ofNat N B, Fin.ofNat N (b + h - E))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ hp
    simp only [openParams, mem_filter, mem_univ, true_and] at hp
    simp only [mem_sigma, mem_range]
    have := u.isLt
    omega
  · rintro ⟨b, d, e, h, E, B, g, j⟩ hp
    simp only [mem_sigma, mem_range] at hp
    simp only [openParams, mem_filter, mem_univ, true_and, Fin.ofNat]
    repeat' rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ hp
    simp only [openParams, mem_filter, mem_univ, true_and] at hp
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.ofNat]
    have := u.isLt
    have := D₅.isLt
    repeat' rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨b, d, e, h, E, B, g, j⟩ hp
    simp only [mem_sigma, mem_range] at hp
    simp only [Fin.ofNat]
    repeat' rw [Nat.mod_eq_of_lt (by omega)]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, and_true]
    omega
  · rintro ⟨u, C₃, B₃, D₃, B₅, D₅, B₇, C₇⟩ hp
    simp only [openParams, mem_filter, mem_univ, true_and] at hp
    have := u.isLt
    simp only
    congr 1 <;> omega

end VolumeConjecture.Expansion.SevenSix
