/-
Kashaev's sum of the three-strand words with two twist regions.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# Kashaev's sum of a word `σ₁ ^ (± k) σ₀ ^ (± l) σ₁ σ₀⁻¹`

Several small knots close such a word.  In its sum the closing conditions and the ranges of the
crossings force the open strand to stay at `0` and the jumps away from it to vanish, the last
crossing is a constant and one jump at the crossing `σ₁` sums by the q-binomial theorem.  What is
left are the two twist regions at three free residues.

## Main definitions

* `VolumeConjecture.Expansion.chainSum`: the sum over a power of one generator.
* `VolumeConjecture.Expansion.chainZero`: the same with no jump of the left strand.
* `VolumeConjecture.Expansion.twistShapeWord`: the word.

## Main results

* `VolumeConjecture.Expansion.chainZero_succ`: the recursion for a twist region.
* `VolumeConjecture.Expansion.chainZero_one`, `chainZero_false_two`, `chainZero_true_two`: short
  twist regions.
* `VolumeConjecture.Expansion.openSum_twistShapeWord`: the sum of the word.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion

variable {N : ℕ} [NeZero N]

/-- The sum over the jumps at `k` crossings of one generator and sign that start from the residue
`C` and add up to the jumps `j`. -/
def chainSum (pos : Bool) : ℕ → Fin N → Fin N × Fin N → ℂ
  | 0, _, j => if j = 0 then 1 else 0
  | k + 1, C, j =>
    ∑ i : Fin N × Fin N, kashaevWeight N pos C i.1 i.2 * chainSum pos k (C + i.1 + i.2) (j - i)

variable {m : ℕ}

/-- A power of a generator at the head of a word. -/
theorem jumpSum_replicate_append (x : Fin (m - 1) × Bool) (k : ℕ)
    (w : List (Fin (m - 1) × Bool)) (b a : Fin m → Fin N) :
    jumpSum (List.replicate k x ++ w) b a =
      ∑ j, chainSum x.2 k (b ⟨x.1.val, by omega⟩ - b ⟨x.1.val + 1, by omega⟩) j *
        jumpSum w (nextLabels x j b) a := by
  induction k generalizing b with
  | zero =>
    simp only [List.replicate, List.nil_append, chainSum, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    congr 1
    funext i
    simp [nextLabels]
  | succ k ih =>
    have hnext : ∀ i j : Fin N × Fin N,
        nextLabels x (j - i) (nextLabels x i b) = nextLabels x j b := fun i j => by
      funext p
      simp only [nextLabels, Prod.fst_sub, Prod.snd_sub]
      split_ifs <;> abel
    simp only [List.replicate_succ, List.cons_append, jumpSum, chainSum, sum_mul, ih, mul_sum]
    rw [eq_comm, sum_comm]
    refine sum_congr rfl fun i _ => (Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_)
    rw [Equiv.subRight_apply, hnext, letterWeight, mul_assoc,
      show nextLabels x i b ⟨x.1.val, by omega⟩ - nextLabels x i b ⟨x.1.val + 1, by omega⟩ =
        b ⟨x.1.val, by omega⟩ - b ⟨x.1.val + 1, by omega⟩ + i.1 + i.2 by
      simp [nextLabels]
      abel]

omit [NeZero N] in
/-- A sum of two labels that is less than `N`. -/
theorem val_add_of_lt {a b : Fin N} (h : (a : ℕ) + b < N) : ((a + b : Fin N) : ℕ) = a + b := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

/-- The range of a power of a generator. -/
theorem lt_of_chainSum_ne_zero (pos : Bool) (k : ℕ) (C : Fin N) (j : Fin N × Fin N)
    (h : chainSum pos k C j ≠ 0) : (C : ℕ) + j.1 + j.2 < N := by
  induction k generalizing C j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [chainSum, hj] at h
  | succ k ih =>
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hw, hc⟩ := mul_ne_zero_iff.1 hi
    have h1 : (C : ℕ) + i.1 + i.2 < N := by_contra fun h' => hw (kashaevWeight_eq_zero h')
    have h2 := ih _ _ hc
    rw [val_add_of_lt (by rw [val_add_of_lt (by omega)]; omega), val_add_of_lt (by omega)] at h2
    have e1 := val_add_of_lt (a := (j - i).1) (b := i.1) (by omega)
    have e2 := val_add_of_lt (a := (j - i).2) (b := i.2) (by omega)
    rw [Prod.fst_sub, sub_add_cancel] at e1
    rw [Prod.snd_sub, sub_add_cancel] at e2
    rw [Prod.fst_sub, Prod.snd_sub] at h2
    omega

/-- The sum over a twist region that does not move its left strand. -/
def chainZero (N : ℕ) [NeZero N] (pos : Bool) (k C D : ℕ) : ℂ :=
  chainSum pos k (Fin.ofNat N C) (0, Fin.ofNat N D)

/-- No crossing at all. -/
theorem chainZero_zero (pos : Bool) {C D : ℕ} (hD : D < N) :
    chainZero N pos 0 C D = if D = 0 then 1 else 0 := by
  simp [chainZero, chainSum, Prod.ext_iff, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt hD]

/-- One more crossing in a twist region. -/
theorem chainZero_succ (pos : Bool) (k : ℕ) {C D : ℕ} (h : C + D < N) :
    chainZero N pos (k + 1) C D =
      ∑ d ∈ range (D + 1), kashaevWeight N pos C 0 d * chainZero N pos k (C + d) (D - d) := by
  have hC : ((Fin.ofNat N C : Fin N) : ℕ) = C := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show C < N by omega)]
  have hD : ((Fin.ofNat N D : Fin N) : ℕ) = D := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show D < N by omega)]
  have hof : ∀ (a : Fin N) (n : ℕ), (a : ℕ) = n → Fin.ofNat N n = a := fun a n e => by
    subst e
    exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [chainZero, chainSum]
  refine (Finset.sum_of_injOn (fun d => ((0 : Fin N), (Fin.ofNat N d : Fin N))) ?_
    (fun d _ => mem_univ _) (fun i _ hi => ?_) fun d hd => ?_).symm
  · intro d hd d' hd' e
    simp only [coe_range, Set.mem_Iio] at hd hd'
    simpa [Prod.ext_iff, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt (show d < N by omega),
      Nat.mod_eq_of_lt (show d' < N by omega)] using e
  · by_contra hne
    obtain ⟨hw, hc⟩ := mul_ne_zero_iff.1 hne
    have h1 : C + (i.1 : ℕ) + i.2 < N :=
      by_contra fun h' => hw (kashaevWeight_eq_zero (by rwa [hC]))
    have h2 := lt_of_chainSum_ne_zero pos k _ _ hc
    rw [val_add_of_lt (by rw [val_add_of_lt (by omega)]; omega), val_add_of_lt (by omega), hC] at h2
    have e1 := val_add_of_lt (a := ((0, Fin.ofNat N D) - i).1) (b := i.1) (by omega)
    have e2 := val_add_of_lt (a := ((0, Fin.ofNat N D) - i).2) (b := i.2) (by omega)
    rw [Prod.fst_sub, sub_add_cancel, Fin.val_zero] at e1
    rw [Prod.snd_sub, sub_add_cancel, hD] at e2
    exact hi ⟨i.2, by simp only [coe_range, Set.mem_Iio]; omega,
      Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) (hof _ _ rfl)⟩
  · rw [mem_range] at hd
    have hd' : ((Fin.ofNat N d : Fin N) : ℕ) = d := by
      simp [Fin.ofNat, Nat.mod_eq_of_lt (show d < N by omega)]
    have e1 : (Fin.ofNat N C : Fin N) + 0 + Fin.ofNat N d = Fin.ofNat N (C + d) :=
      (hof _ _ (by rw [add_zero, val_add_of_lt (by omega), hC, hd'])).symm
    have e2 : ((0 : Fin N), (Fin.ofNat N D : Fin N)) - (0, Fin.ofNat N d) =
        (0, Fin.ofNat N (D - d)) := by
      refine Prod.ext (sub_zero _) (hof _ _ ?_).symm
      simp only [Prod.snd_sub]
      rw [Fin.sub_val_of_le (by rw [Fin.le_def, hd', hD]; omega), hD, hd']
    rw [e1, e2, hC, hd', Fin.val_zero, chainZero]

/-- The word `σ₁ ^ (± k) σ₀ ^ (± l) σ₁ σ₀⁻¹` on three strands. -/
def twistShapeWord (s₁ s₀ : Bool) (k l : ℕ) : List (Fin (3 - 1) × Bool) :=
  List.replicate k (1, s₁) ++ (List.replicate l (0, s₀) ++ [(1, true), (0, false)])

/-- The residues and jumps that the closed word forces, in integers. -/
theorem forced_jumps {n b₁ B₁ D₁ B₂ D₂ B₅ D₅ B₆ D₆ C₁ C₂ C₅ C₆ : ℤ}
    (_hb : 0 ≤ b₁) (hB₁ : 0 ≤ B₁) (hD₁ : 0 ≤ D₁) (hB₂ : 0 ≤ B₂) (hD₂ : 0 ≤ D₂) (hB₅ : 0 ≤ B₅)
    (hD₅ : 0 ≤ D₅) (hB₆ : 0 ≤ B₆) (hD₆ : 0 ≤ D₆) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₅ : 0 ≤ C₅)
    (hC₆ : 0 ≤ C₆) (h₁ : C₁ + B₁ + D₁ < n) (h₂ : C₂ + B₂ + D₂ < n) (h₅ : C₅ + B₅ + D₅ < n)
    (h₆ : C₆ + B₆ + D₆ < n) (hbn : b₁ < n) (e₁ : B₂ + B₆ = 0 ∨ B₂ + B₆ = n)
    (e₂ : B₁ + B₅ - D₂ - D₆ - 1 = 0 ∨ B₁ + B₅ - D₂ - D₆ - 1 = n ∨
      B₁ + B₅ - D₂ - D₆ - 1 = -n)
    (e₃ : D₁ + D₅ + 1 = n) (e₄ : C₂ + b₁ + B₁ = 0 ∨ C₂ + b₁ + B₁ = n ∨ C₂ + b₁ + B₁ = 2 * n)
    (e₅ : C₅ - (C₁ + B₁ + D₁ - D₂) = 0 ∨ C₅ - (C₁ + B₁ + D₁ - D₂) = n)
    (e₆ : C₆ + D₆ + B₆ + b₁ + 1 = n) :
    b₁ = 0 ∧ B₁ = 0 ∧ B₂ = 0 ∧ B₆ = 0 ∧ C₂ = 0 ∧ B₅ + n = 1 + D₂ + D₆ ∧
      C₅ = C₁ + D₁ - D₂ ∧ C₆ + D₆ + 1 = n ∧ D₂ ≤ C₁ + D₁ ∧ C₁ + B₅ ≤ D₂ := by
  omega

/-- A small multiple of a number is `0`, the number or its double up to sign. -/
theorem eq_or_of_dvd {n x : ℤ} (h : n ∣ x) (hn : 0 < n) (hl : -2 * n < x) (hu : x < 3 * n) :
    x = 0 ∨ x = n ∨ x = -n ∨ x = 2 * n := by
  obtain ⟨t, rfl⟩ := h
  have h1 : -2 < t := lt_of_mul_lt_mul_left (by linarith) hn.le
  have h2 : t < 3 := lt_of_mul_lt_mul_left (by linarith) hn.le
  obtain rfl | rfl | rfl | rfl : t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
  all_goals omega

/-- The range of a configuration of the closed word and the configuration in three residues. -/
theorem forced_config {b : Fin 2 → Fin N} {j₁ j₂ j₅ j₆ : Fin N × Fin N}
    (h₁ : ((b 0 - b 1 : Fin N) : ℕ) + j₁.1 + j₁.2 < N)
    (h₂ : ((0 - (b 0 + j₁.1) : Fin N) : ℕ) + j₂.1 + j₂.2 < N)
    (h₅ : ((b 0 + j₁.1 - j₂.2 - (b 1 - j₁.2) : Fin N) : ℕ) + j₅.1 + j₅.2 < N)
    (h₆ : ((0 + j₂.1 - (b 0 + j₁.1 - j₂.2 + j₅.1) : Fin N) : ℕ) + j₆.1 + j₆.2 < N)
    (t₀ : 0 + j₂.1 + j₆.1 = 0) (t₁ : b 0 + j₁.1 - j₂.2 + j₅.1 - j₆.2 = b 0 + 1)
    (t₂ : b 1 - j₁.2 - j₅.2 = b 1 + 1) :
    b 0 = 0 ∧ j₁.1 = 0 ∧ j₂.1 = 0 ∧ j₆.1 = 0 ∧
      (j₂.2 : ℕ) ≤ ((b 0 - b 1 : Fin N) : ℕ) + j₁.2 ∧
      ((b 0 - b 1 : Fin N) : ℕ) + j₅.1 ≤ j₂.2 := by
  have hn : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (N : ℤ) ∣ ((1 : Fin N) : ℤ) - 1 := by
    refine ⟨-(((1 : ℕ) / N : ℕ) : ℤ), ?_⟩
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div 1 N)
    rw [Fin.val_one']
    push_cast at h ⊢
    linear_combination h
  -- the residues of the four sums
  obtain ⟨o, ho⟩ := hN1
  obtain ⟨g₁, hg₁⟩ := dvd_val_sub (b 0) (b 1)
  obtain ⟨p, hp⟩ := dvd_val_add (b 0) j₁.1
  obtain ⟨g₂, hg₂⟩ := dvd_val_neg (b 0 + j₁.1)
  obtain ⟨u, hu⟩ := dvd_val_sub (b 0 + j₁.1) j₂.2
  obtain ⟨v, hv⟩ := dvd_val_sub (b 1) j₁.2
  obtain ⟨g₅, hg₅⟩ := dvd_val_sub (b 0 + j₁.1 - j₂.2) (b 1 - j₁.2)
  obtain ⟨r, hr⟩ := dvd_val_add (b 0 + j₁.1 - j₂.2) j₅.1
  obtain ⟨g₆, hg₆⟩ := dvd_val_sub j₂.1 (b 0 + j₁.1 - j₂.2 + j₅.1)
  obtain ⟨s₀, hs₀⟩ := dvd_val_add j₂.1 j₆.1
  obtain ⟨s₁, hs₁⟩ := dvd_val_sub (b 0 + j₁.1 - j₂.2 + j₅.1) j₆.2
  obtain ⟨s₁', hs₁'⟩ := dvd_val_add (b 0) 1
  obtain ⟨s₂, hs₂⟩ := dvd_val_sub (b 1 - j₁.2) j₅.2
  obtain ⟨s₂', hs₂'⟩ := dvd_val_add (b 1) 1
  simp only [zero_add, zero_sub] at h₂ h₆ t₀
  rw [t₀, Fin.val_zero, Nat.cast_zero] at hs₀
  rw [t₁] at hs₁
  rw [t₂] at hs₂
  have := (b 0).isLt
  have := (b 1).isLt
  have := j₅.2.isLt
  have := j₆.2.isLt
  have e₁ := eq_or_of_dvd (x := ((j₂.1 : ℕ) : ℤ) + (j₆.1 : ℕ))
    ⟨-s₀, by linear_combination -hs₀⟩ hn (by omega) (by omega)
  have e₂ := eq_or_of_dvd
    (x := ((j₁.1 : ℕ) : ℤ) + (j₅.1 : ℕ) - (j₂.2 : ℕ) - (j₆.2 : ℕ) - 1)
    ⟨-p - u - r - s₁ + s₁' + o, by linear_combination -hp - hu - hr - hs₁ + hs₁' + ho⟩
    hn (by omega) (by omega)
  have e₃ := eq_or_of_dvd (x := ((j₁.2 : ℕ) : ℤ) + (j₅.2 : ℕ) + 1)
    ⟨v + s₂ - s₂' - o, by linear_combination hv + hs₂ - hs₂' - ho⟩ hn (by omega) (by omega)
  have e₄ := eq_or_of_dvd (x := ((-(b 0 + j₁.1) : Fin N) : ℤ) + (b 0 : ℕ) + (j₁.1 : ℕ))
    ⟨g₂ - p, by linear_combination hg₂ - hp⟩ hn (by omega) (by omega)
  have e₅ := eq_or_of_dvd
    (x := ((b 0 + j₁.1 - j₂.2 - (b 1 - j₁.2) : Fin N) : ℤ) -
      (((b 0 - b 1 : Fin N) : ℤ) + (j₁.1 : ℕ) + (j₁.2 : ℕ) - (j₂.2 : ℕ)))
    ⟨g₅ + u + p - v - g₁, by linear_combination hg₅ + hu + hp - hv - hg₁⟩ hn (by omega) (by omega)
  have e₆ := eq_or_of_dvd
    (x := ((j₂.1 - (b 0 + j₁.1 - j₂.2 + j₅.1) : Fin N) : ℤ) + (j₆.2 : ℕ) + (j₆.1 : ℕ) +
      (b 0 : ℕ) + 1)
    ⟨g₆ - s₀ + s₁ - s₁' - o, by linear_combination hg₆ - hs₀ + hs₁ - hs₁' - ho⟩
    hn (by omega) (by omega)
  clear ho hg₁ hp hg₂ hu hv hg₅ hr hg₆ hs₀ hs₁ hs₁' hs₂ hs₂' t₀ t₁ t₂
  obtain ⟨a1, a2, a3, a4, -, -, -, -, a5, a6⟩ := forced_jumps (n := (N : ℤ))
    (b₁ := (b 0 : ℕ)) (B₁ := (j₁.1 : ℕ)) (D₁ := (j₁.2 : ℕ)) (B₂ := (j₂.1 : ℕ))
    (D₂ := (j₂.2 : ℕ)) (B₅ := (j₅.1 : ℕ)) (D₅ := (j₅.2 : ℕ)) (B₆ := (j₆.1 : ℕ))
    (D₆ := (j₆.2 : ℕ)) (C₁ := ((b 0 - b 1 : Fin N) : ℕ))
    (C₂ := ((-(b 0 + j₁.1) : Fin N) : ℕ))
    (C₅ := ((b 0 + j₁.1 - j₂.2 - (b 1 - j₁.2) : Fin N) : ℕ))
    (C₆ := ((j₂.1 - (b 0 + j₁.1 - j₂.2 + j₅.1) : Fin N) : ℕ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, by omega, by omega⟩ <;>
    · rw [Fin.val_zero]
      omega

/-- The symbols at complementary indices. -/
theorem qPochhammer_reflect {n : ℕ} (hn : n < N) :
    qPochhammer (root N) (N - 1 - n) * qPochhammer (root N) n =
      N * ((-1) ^ n * root N ^ (n + 1).choose 2) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have h := Canon.Kashaev.qPochhammer_mul_inv hq hn
  rw [Canon.Kashaev.qPochhammer_inv (hq.ne_zero (NeZero.ne N))] at h
  have hS : (((-1 : ℂ) ^ n) ^ 2) = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hT : root N ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ (hq.ne_zero (NeZero.ne N))
  field_simp at h
  linear_combination ((-1 : ℂ) ^ n) * h -
    (qPochhammer (root N) (N - 1 - n) * qPochhammer (root N) n) * hS

/-- The last crossing of the word is a constant. -/
theorem kashaevWeight_false_last {d : ℕ} (hd : d < N) :
    kashaevWeight N false (N - 1 - d) 0 d = (root N)⁻¹ := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have h := qPochhammer_reflect hd
  have h1 := Canon.Kashaev.qPochhammer_ne_zero hq hd
  have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - d < N by omega)
  rw [kashaevWeight, if_pos (by omega), show N - 1 - (N - 1 - d) - 0 - d = 0 by omega]
  simp only [crossingExponent, cond_false, Nat.cast_zero, sub_zero, zero_add, qPochhammer,
    prod_range_zero, one_mul, mul_one, Nat.choose_succ_self, add_zero]
  simp only [qPochhammer] at h h1 h2
  rw [zpow_add₀ (hq.ne_zero (NeZero.ne N)), zpow_natCast, _root_.zpow_neg_one]
  field_simp
  linear_combination -(root N)⁻¹ * h

/-- The jump at the crossing `σ₁` sums by the q-binomial theorem. -/
theorem sum_kashaevWeight_true {j M : ℕ} (h : j + M < N) :
    ∑ e ∈ range (M + 1), kashaevWeight N true j e (N - 1 - (M + j)) * (root N)⁻¹ =
      (-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
        (qPochhammer (root N) (M + j) / qPochhammer (root N) j) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  set D := N - 1 - (M + j) with hD
  have hDN : (D : ℤ) = (N : ℤ) - 1 - M - j := by omega
  have hterm : ∀ e ∈ range (M + 1), kashaevWeight N true j e D * (root N)⁻¹ =
      (N * ((-1) ^ D * root N ^ (D + 1).choose 2) / (qPochhammer (root N) j *
          qPochhammer (root N) D) * root N ^ (-((1 + (M : ℤ)) * (1 + j)))) *
        ((-1) ^ e * root N ^ e.choose 2 * (root N ^ (-(M : ℤ))) ^ e /
          (qPochhammer (root N) e * qPochhammer (root N) (M - e))) := by
    intro e he
    rw [mem_range] at he
    have hx : root N ^ (crossingExponent true j e D + ((e + 1).choose 2 : ℕ) +
          ((D + 1).choose 2 : ℕ)) * (root N)⁻¹ =
        root N ^ (D + 1).choose 2 * root N ^ (-((1 + (M : ℤ)) * (1 + j))) *
          (root N ^ e.choose 2 * (root N ^ (-(M : ℤ))) ^ e) := by
      rw [← _root_.zpow_neg_one, ← zpow_natCast _ ((D + 1).choose 2),
        ← zpow_natCast _ (e.choose 2), ← zpow_natCast _ e, ← zpow_mul]
      simp only [← zpow_add₀ hq0]
      refine Canon.Kashaev.zpow_eq_zpow hq ⟨1 + (j : ℤ) + e, ?_⟩
      rw [Nat.choose_succ_succ' e, Nat.choose_one_right]
      simp only [crossingExponent, cond_true]
      push_cast
      linear_combination (1 + (j : ℤ) + e) * hDN
    rw [kashaevWeight, if_pos (by omega), show N - 1 - j - e - D = M - e by omega, pow_add]
    calc _ = N * ((-1) ^ e * (-1) ^ D) *
          (root N ^ (crossingExponent true j e D + ((e + 1).choose 2 : ℕ) +
            ((D + 1).choose 2 : ℕ)) * (root N)⁻¹) /
          (qPochhammer (root N) (M - e) * qPochhammer (root N) j * qPochhammer (root N) e *
            qPochhammer (root N) D) := by ring
      _ = _ := by rw [hx]; ring
  have hprod : ∏ r ∈ range M, (1 - root N ^ (-(M : ℤ)) * root N ^ r) =
      qPochhammer (root N)⁻¹ M := by
    rw [qPochhammer, ← prod_range_reflect]
    refine prod_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hq0]
    congr 2
    omega
  have hM := Canon.Kashaev.qPochhammer_ne_zero hq (show M < N by omega)
  have hj := Canon.Kashaev.qPochhammer_ne_zero hq (show j < N by omega)
  have hD' := Canon.Kashaev.qPochhammer_ne_zero hq (show D < N by omega)
  have href := qPochhammer_reflect (show D < N by omega)
  rw [show N - 1 - D = M + j by omega] at href
  rw [sum_congr rfl hterm, ← mul_sum, sum_div_qPochhammer_eq_prod hq (by omega), hprod,
    Canon.Kashaev.qPochhammer_inv hq0, ← href, sub_eq_add_neg, zpow_add₀ hq0,
    _root_.zpow_neg _ ((_ : ℕ) : ℤ),
    zpow_natCast]
  field_simp

/-- A residue of a label that is one label more below the top. -/
theorem val_neg_one_sub (a : Fin N) : ((-1 - a : Fin N) : ℕ) = N - 1 - a := by
  have h := congrArg Fin.val (show (-1 - a : Fin N) + (a + 1) = 0 by abel)
  simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.add_mod_mod] at h
  rw [← Nat.add_assoc] at h
  have := a.isLt
  have := (-1 - a : Fin N).isLt
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
  obtain rfl : t = 1 := by
    rcases t with - | - | t
    · omega
    · rfl
    · nlinarith
  omega

/-- Three strands in coordinates. -/
theorem cons_zero_eq (b : Fin 2 → Fin N) : (Fin.cons 0 b : Fin 3 → Fin N) = ![0, b 0, b 1] := by
  funext i
  fin_cases i <;> rfl

/-- The sum of the closed word over all jumps at its two twist regions and two crossings. -/
theorem openSum_twistShapeWord_eq_sum (s₁ s₀ : Bool) (k l : ℕ) :
    openSum (n := 2) N (twistShapeWord s₁ s₀ k l) =
      ∑ x : (Fin 2 → Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) ×
          (Fin N × Fin N),
        chainSum s₁ k (x.1 0 - x.1 1) x.2.1 *
          (chainSum s₀ l (0 - (x.1 0 + x.2.1.1)) x.2.2.1 *
            (kashaevWeight N true
                (x.1 0 + x.2.1.1 - x.2.2.1.2 - (x.1 1 - x.2.1.2) : Fin N)
                x.2.2.2.1.1 x.2.2.2.1.2 *
              (kashaevWeight N false
                  (0 + x.2.2.1.1 - (x.1 0 + x.2.1.1 - x.2.2.1.2 + x.2.2.2.1.1) : Fin N)
                  x.2.2.2.2.1 x.2.2.2.2.2 *
                if 0 + x.2.2.1.1 + x.2.2.2.2.1 = 0 ∧
                  x.1 0 + x.2.1.1 - x.2.2.1.2 + x.2.2.2.1.1 - x.2.2.2.2.2 = x.1 0 + 1 ∧
                  x.1 1 - x.2.1.2 - x.2.2.2.1.2 = x.1 1 + 1 then (1 : ℂ) else 0))) := by
  have e1 : ∀ (s : Bool) (j : Fin N × Fin N) (x y z : Fin N),
      nextLabels (m := 3) (1, s) j ![x, y, z] = ![x, y + j.1, z - j.2] := fun s j x y z => by
    funext i
    fin_cases i <;> simp [nextLabels]
  have e0 : ∀ (s : Bool) (j : Fin N × Fin N) (x y z : Fin N),
      nextLabels (m := 3) (0, s) j ![x, y, z] = ![x + j.1, y - j.2, z] := fun s j x y z => by
    funext i
    fin_cases i <;> simp [nextLabels]
  simp only [openSum, twistShapeWord, jumpSum_replicate_append, cons_zero_eq, e1, jumpSum,
    letterWeight, e0, Fintype.sum_prod_type, mul_sum]
  repeat refine sum_congr rfl fun _ _ => ?_
  simp only [Fin.forall_fin_succ, funext_iff, IsEmpty.forall_iff, and_true]
  rfl

/-- The parameters of the configurations of the closed word. -/
def twistParams (N : ℕ) : Finset (Fin N × Fin N × Fin N × Fin N) :=
  univ.filter fun p => (p.1 : ℕ) + p.2.1 < N ∧ (p.2.2.1 : ℕ) ≤ p.1 + p.2.1 ∧
    (p.1 : ℕ) + p.2.2.2 ≤ p.2.2.1

/-- The sum of the closed word over the parameters. -/
theorem openSum_twistShapeWord_eq_sum_params (s₁ s₀ : Bool) (k l : ℕ) :
    openSum (n := 2) N (twistShapeWord s₁ s₀ k l) =
      ∑ p ∈ twistParams N, chainZero N s₀ l 0 p.2.2.1 * (chainZero N s₁ k p.1 p.2.1 *
        (kashaevWeight N true (p.1 + p.2.1 - p.2.2.1) p.2.2.2 (N - 1 - p.2.1) * (root N)⁻¹)) := by
  rw [openSum_twistShapeWord_eq_sum]
  refine (Finset.sum_of_injOn (fun p => (![0, -p.1], (0, p.2.1), (0, p.2.2.1),
    (p.2.2.2, -1 - p.2.1), (0, p.2.2.2 - 1 - p.2.2.1))) ?_ (fun p _ => mem_univ _)
    (fun x _ hx => ?_) fun p hp => ?_).symm
  · intro p _ p' _ e
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨h0, h1, h2, ⟨h3, -⟩, -⟩ := e
    have h0' := congrFun h0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_inj] at h0'
    exact Prod.ext h0' (Prod.ext h1 (Prod.ext h2 h3))
  · obtain ⟨b, j₁, j₂, j₅, j₆⟩ := x
    by_contra hne
    simp only [mul_ne_zero_iff, ne_eq, ite_eq_right_iff, not_forall] at hne
    obtain ⟨h1, h2, h5, h6, ⟨t₀, t₁, t₂⟩, -⟩ := hne
    have r1 := lt_of_chainSum_ne_zero _ _ _ _ h1
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := forced_config r1 (lt_of_chainSum_ne_zero _ _ _ _ h2)
      (by_contra fun h => h5 (kashaevWeight_eq_zero h))
      (by_contra fun h => h6 (kashaevWeight_eq_zero h)) t₀ t₁ t₂
    refine hx ⟨(b 0 - b 1, j₁.2, j₂.2, j₅.1),
      mem_filter.2 ⟨mem_univ _, by simp only; omega, a₅, a₆⟩, ?_⟩
    rw [a₁, a₂, zero_add, zero_sub] at t₁
    simp only [Prod.ext_iff, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨a₁.symm, by rw [a₁, zero_sub, neg_neg]⟩, ⟨a₂.symm, trivial⟩, ⟨a₃.symm, trivial⟩,
      ⟨trivial, ?_⟩,
      a₄.symm, ?_⟩
    · calc -1 - j₁.2 = b 1 - j₁.2 - (b 1 + 1) := by abel
        _ = j₅.2 := by rw [← t₂]; abel
    · calc j₅.1 - 1 - j₂.2 = -j₂.2 + j₅.1 - (0 + 1) := by abel
        _ = j₆.2 := by rw [← t₁]; abel
  · obtain ⟨C, D₁, D₂, e⟩ := p
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hp
    simp only at h1 h2 h3
    have hid : ∀ a : Fin N, Fin.ofNat N (a : ℕ) = a := fun a =>
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have v5 : ((0 + 0 - D₂ - (-C - D₁) : Fin N) : ℕ) = C + D₁ - D₂ := by
      rw [show (0 + 0 - D₂ - (-C - D₁) : Fin N) = C + D₁ - D₂ by abel,
        Fin.sub_val_of_le (by rw [Fin.le_def, val_add_of_lt h1]; omega), val_add_of_lt h1]
    have v6 : ((0 + 0 - (0 + 0 - D₂ + e) : Fin N) : ℕ) = N - 1 - (N - 1 - (D₂ - e)) := by
      rw [show (0 + 0 - (0 + 0 - D₂ + e) : Fin N) = D₂ - e by abel,
        Fin.sub_val_of_le (by rw [Fin.le_def]; omega)]
      omega
    have v7 : ((e - 1 - D₂ : Fin N) : ℕ) = N - 1 - (D₂ - e) := by
      rw [show e - 1 - D₂ = -1 - (D₂ - e) by abel, val_neg_one_sub,
        Fin.sub_val_of_le (by rw [Fin.le_def]; omega)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [if_pos ⟨by abel, by abel, by abel⟩, mul_one, v5, v6, v7, val_neg_one_sub, Fin.val_zero,
      kashaevWeight_false_last (show N - 1 - (D₂ - e : ℕ) < N by omega), chainZero, chainZero,
      hid, hid, hid, show (0 : Fin N) - -C = C by abel,
      show (0 : Fin N) - (0 + 0) = Fin.ofNat N 0 by rw [add_zero, sub_zero]; exact (hid 0).symm]
    ring

/-- **The sum of a word with two twist regions.** -/
theorem openSum_twistShapeWord (s₁ s₀ : Bool) (k l : ℕ) :
    openSum (n := 2) N (twistShapeWord s₁ s₀ k l) =
      ∑ C ∈ range N, ∑ M ∈ range (N - C), chainZero N s₀ l 0 (C + M) *
        ∑ j ∈ range (N - C - M), chainZero N s₁ k C (M + j) *
          ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
            (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) := by
  rw [openSum_twistShapeWord_eq_sum_params]
  have hR : ∀ C ∈ range N, ∀ M ∈ range (N - C), chainZero N s₀ l 0 (C + M) *
      ∑ j ∈ range (N - C - M), chainZero N s₁ k C (M + j) *
        ((-1) ^ M * root N ^ (-((1 + (M : ℤ)) * (1 + j)) - ((M + 1).choose 2 : ℕ)) *
          (qPochhammer (root N) (M + j) / qPochhammer (root N) j)) =
      ∑ j ∈ range (N - C - M), ∑ e ∈ range (M + 1), chainZero N s₀ l 0 (C + M) *
        (chainZero N s₁ k C (M + j) *
          (kashaevWeight N true j e (N - 1 - (M + j)) * (root N)⁻¹)) := by
    intro C _ M _
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← sum_kashaevWeight_true (show j + M < N by omega), mul_sum, mul_sum]
  rw [sum_congr rfl fun C hC => sum_congr rfl fun M hM => hR C hC M hM]
  simp only [sum_sigma']
  refine sum_nbij'
    (fun p => ⟨p.1, ⟨p.2.2.1 - p.1, ⟨p.1 + p.2.1 - p.2.2.1, p.2.2.2⟩⟩⟩)
    (fun q => (Fin.ofNat N q.1, Fin.ofNat N (q.2.1 + q.2.2.1), Fin.ofNat N (q.1 + q.2.1),
      Fin.ofNat N q.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, D₁, D₂, e⟩ hp
    simp only [twistParams, mem_filter, mem_univ, true_and] at hp
    simp only [mem_sigma, mem_range]
    have := C.isLt
    omega
  · rintro ⟨C, M, j, e⟩ hq
    simp only [mem_sigma, mem_range] at hq
    simp only [twistParams, mem_filter, mem_univ, true_and, Fin.ofNat]
    rw [Nat.mod_eq_of_lt (show C < N by omega), Nat.mod_eq_of_lt (show M + j < N by omega),
      Nat.mod_eq_of_lt (show C + M < N by omega), Nat.mod_eq_of_lt (show e < N by omega)]
    omega
  · rintro ⟨C, D₁, D₂, e⟩ hp
    simp only [twistParams, mem_filter, mem_univ, true_and] at hp
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.ofNat]
    have := C.isLt
    have := D₁.isLt
    have := D₂.isLt
    have := e.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨C, M, j, e⟩ hq
    simp only [mem_sigma, mem_range] at hq
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt (show C < N by omega), Nat.mod_eq_of_lt (show M + j < N by omega),
      Nat.mod_eq_of_lt (show C + M < N by omega), Nat.mod_eq_of_lt (show e < N by omega),
      Nat.add_sub_cancel_left, show C + (M + j) - (C + M) = j by omega]
  · rintro ⟨C, D₁, D₂, e⟩ hp
    simp only [twistParams, mem_filter, mem_univ, true_and] at hp
    simp only
    rw [show (C : ℕ) + ((D₂ : ℕ) - C) = D₂ by omega,
      show (D₂ : ℕ) - C + ((C : ℕ) + D₁ - D₂) = D₁ by omega]

/-- A negative crossing at the residue `0` is a constant. -/
theorem kashaevWeight_false_zero {d : ℕ} (hd : d < N) :
    kashaevWeight N false 0 0 d = (root N)⁻¹ := by
  rw [← kashaevWeight_false_last hd]
  rw [kashaevWeight, kashaevWeight, if_pos (by omega), if_pos (by omega),
    show N - 1 - 0 - 0 - d = N - 1 - d by omega,
    show N - 1 - (N - 1 - d) - 0 - d = 0 by omega]
  simp [crossingExponent, qPochhammer]

/-- A positive crossing without a jump of the left strand. -/
theorem kashaevWeight_true_zero {C d : ℕ} (h : C + d < N) :
    kashaevWeight N true C 0 d = (-1) ^ C * root N ^ (C + d + 1 + C.choose 2) *
      (qPochhammer (root N) (C + d) / (qPochhammer (root N) C * qPochhammer (root N) d)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have href := qPochhammer_reflect h
  have h1 := Canon.Kashaev.qPochhammer_ne_zero hq (show N - 1 - (C + d) < N by omega)
  have h2 := Canon.Kashaev.qPochhammer_ne_zero hq (show C < N by omega)
  have h3 := Canon.Kashaev.qPochhammer_ne_zero hq (show d < N by omega)
  have he : root N ^ (crossingExponent true C (0 : ℕ) d + ((0 + 1).choose 2 : ℕ) +
       ((d + 1).choose 2 : ℕ)) =
      root N ^ (C + d + 1 + C.choose 2) * root N ^ (C + d + 1).choose 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
    congr 1
    have hd := choose_two_succ C
    rw [choose_two_runs, hd]
    have := sq_add_self C
    rw [hd] at this
    simp only [crossingExponent, cond_true, zero_add, Nat.choose_succ_self]
    push_cast
    have h' : ((C : ℤ) ^ 2 + C) = (C.choose 2 + C : ℕ) + (C.choose 2 + C : ℕ) := by
      exact_mod_cast this
    push_cast at h'
    linear_combination h'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [kashaevWeight, if_pos (by omega), he, show N - 1 - C - 0 - d = N - 1 - (C + d) by omega,
    zero_add, show qPochhammer (root N) 0 = 1 from rfl, mul_one]
  have hS : ((-1 : ℂ) ^ C) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_add (-1 : ℂ) C d] at href
  field_simp
  linear_combination (-(-1) ^ C) * href -
    (N * (-1) ^ d * root N ^ (C + d + 1).choose 2) * hS

/-- A single crossing of a twist region. -/
theorem chainZero_one (pos : Bool) {C D : ℕ} (h : C + D < N) :
    chainZero N pos 1 C D = kashaevWeight N pos C 0 D := by
  rw [chainZero_succ pos 0 h, sum_eq_single D]
  · rw [chainZero_zero pos (by omega), if_pos (Nat.sub_self D), mul_one]
  · intro d hd hne
    rw [mem_range] at hd
    rw [chainZero_zero pos (by omega), if_neg (by omega), mul_zero]
  · simp

/-- Two negative crossings. -/
theorem chainZero_false_two {v : ℕ} (hv : v < N) :
    chainZero N false 2 0 v =
      N * root N ^ (-2 : ℤ) / qPochhammer (root N) (N - 1 - v) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hterm : ∀ u ∈ range (v + 1),
      kashaevWeight N false 0 0 u * chainZero N false 1 (0 + u) (v - u) =
      N * root N ^ (-2 : ℤ) / qPochhammer (root N) (N - 1 - v) *
        ((-1) ^ (v - u) * root N ^ (v - u + 1).choose 2 /
          (qPochhammer (root N) (v - u) * qPochhammer (root N) (v - (v - u)))) := by
    intro u hu
    rw [mem_range] at hu
    rw [kashaevWeight_false_zero (show u < N by omega), chainZero_one false (by omega),
      kashaevWeight, if_pos (by omega), show N - 1 - (0 + u) - 0 - (v - u) = N - 1 - v by omega,
      show v - (v - u) = u by omega]
    simp only [crossingExponent, cond_false, Nat.cast_zero, sub_zero, zero_add, qPochhammer,
      prod_range_zero, mul_one, Nat.choose_succ_self, add_zero]
    rw [zpow_add₀ hq0, zpow_natCast, show (-2 : ℤ) = -1 + -1 from rfl, zpow_add₀ hq0,
      _root_.zpow_neg_one]
    ring
  have hrefl := Finset.sum_range_reflect (fun i => (-1 : ℂ) ^ i * root N ^ (i + 1).choose 2 /
    (qPochhammer (root N) i * qPochhammer (root N) (v - i))) (v + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [chainZero_succ false 1 (by omega), sum_congr rfl hterm, ← mul_sum, hrefl,
    sum_div_qPochhammer_eq_one hq hv, mul_one]

/-- Two positive crossings. -/
theorem chainZero_true_two {C D : ℕ} (h : C + D < N) :
    chainZero N true 2 C D = root N ^ (C + D + 2 + C ^ 2) *
      (qPochhammer (root N) (C + D) ^ 2 /
        (qPochhammer (root N) C ^ 2 * qPochhammer (root N) D)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq hn
  have hterm : ∀ u ∈ range (D + 1),
      kashaevWeight N true C 0 u * chainZero N true 1 (C + u) (D - u) =
      root N ^ (C + D + 2 + C ^ 2) * qPochhammer (root N) (C + D) / qPochhammer (root N) C *
        ((-1) ^ u * root N ^ u.choose 2 * (root N ^ (C + 1)) ^ u /
          (qPochhammer (root N) u * qPochhammer (root N) (D - u))) := by
    intro u hu
    rw [mem_range] at hu
    rw [chainZero_one true (by omega), kashaevWeight_true_zero (by omega),
      kashaevWeight_true_zero (by omega), show C + u + (D - u) = C + D by omega]
    have he : root N ^ (C + u + 1 + C.choose 2) * root N ^ (C + D + 1 + (C + u).choose 2) =
        root N ^ (C + D + 2 + C ^ 2) * (root N ^ u.choose 2 * (root N ^ (C + 1)) ^ u) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have h1 := sq_add_self C
      have h2 := choose_two_runs C u
      rw [choose_two_succ (C + u), choose_two_succ C, choose_two_succ u] at h2
      rw [choose_two_succ C] at h1
      linarith
    have hS : ((-1 : ℂ) ^ C) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hu' := mul_inv_cancel₀ (hp (C + u) (by omega))
    rw [pow_add (-1 : ℂ) C u]
    linear_combination (norm := ring) (qPochhammer (root N) (C + D) /
      (qPochhammer (root N) C * qPochhammer (root N) u * qPochhammer (root N) (D - u)) *
        (-1) ^ u) * (((-1 : ℂ) ^ C) ^ 2 * (root N ^ (C + u + 1 + C.choose 2) *
          root N ^ (C + D + 1 + (C + u).choose 2)) * hu' + ((-1 : ℂ) ^ C) ^ 2 * he +
        root N ^ (C + D + 2 + C ^ 2) * (root N ^ u.choose 2 * (root N ^ (C + 1)) ^ u) * hS)
  have hprod := qPochhammer_mul_prod (root N) C D
  have := hp C (by omega)
  rw [chainZero_succ true 1 h, sum_congr rfl hterm, ← mul_sum,
    sum_div_qPochhammer_eq_prod hq (by omega), ← hprod]
  field_simp

end VolumeConjecture.Expansion

end
