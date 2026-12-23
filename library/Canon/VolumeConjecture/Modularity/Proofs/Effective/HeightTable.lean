/-
A certified table of the heights.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Table
import Canon.VolumeConjecture.Modularity.Proofs.Effective.HeightSeries
import Canon.VolumeConjecture.Modularity.Proofs.Effective.HeightTable.Data
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.Packed
import Mathlib.Tactic.IntervalCases

/-!
# The table of heights

The entries bound `2 ^ 30` times the height at `i / 256 + j / 64 √-1` from above and exceed it by
at most `slack`.  They are checked in natural numbers against partial sums of the series of the
height with the tail from summation by parts; near the origin of the real line against the table
of Lobachevsky's function.

## Main definitions

* `VolumeConjecture.ModularityAux.HeightTable.up`: an entry.

## Main results

* `VolumeConjecture.ModularityAux.HeightTable.le_up`, `sub_slack_le`: the bounds.
-/

open Set VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- Continues with the value of `a`, computed first; the raw recursor costs the kernel less than
a match. -/
noncomputable def natForce {α : Type} (a : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun k _ => f (Nat.succ k)) a

theorem natForce_eq {α : Type} (a : ℕ) (f : ℕ → α) : natForce a f = f a := by
  cases a <;> rfl

namespace HeightTable

/-- Words of `w` bits put into one number, the first at the bottom. -/
def packWords (w : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun x T => Nat.add (Nat.shiftLeft T w) x) 0

/-- The whole table. -/
def table : ℕ :=
  packWords 1344 (rows.map (packWords 352))

/-- The entry at `i / 256 + j / 64 √-1`. -/
def up (i j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight table (Nat.mul 32 (Nat.add (Nat.mul 42 i) j))) 4294967295

/-- The greatest excess of an entry. -/
def slack : ℕ := 8192

/-! ### The ingredients -/

/-- The lower ends of the enclosures of `sin (π r / 128)`. -/
def sineLow : ℕ := pack (fun r => (GridTable.sinValue r).1.toNat) 129

/-- The upper ends of the enclosures of `sin (π r / 128)`. -/
def sineHigh : ℕ := pack (fun r => (GridTable.sinValue r).2.toNat) 129

/-- A bound from below of `2 ^ 40 exp (-π j / 32)`. -/
def expLow : ℕ → ℕ
  | 0 => 1099511627776
  | j + 1 => Nat.div (Nat.mul (expLow j) 996696803641) 1099511627776

/-- A bound from above of `2 ^ 40 exp (-π j / 32)`. -/
def expHigh : ℕ → ℕ
  | 0 => 1099511627776
  | j + 1 => Nat.div (Nat.add (Nat.mul (expHigh j) 996696803642) 1099511627775) 1099511627776

/-- A continuation taking the bound of the next power and the positive and negative parts of the
lower and upper bounds of a partial sum. -/
abbrev SumCont : Type := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Adds the terms `q ^ k sin (2π k i / 256) / k²`, `k₀ ≤ k < k₀ + n`, in units of `2⁻⁷⁰`. -/
noncomputable def seriesScan (i qLo qHi : ℕ) (cont : SumCont) (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ Q pl ph nl nh => cont Q pl ph nl nh)
    (fun _ ih k P Q pl ph nl nh =>
      natForce (Nat.mod (Nat.mul k i) 256) fun m =>
      Bool.rec
        (ih (Nat.succ k) (Nat.div (Nat.mul P qLo) 1099511627776)
          (Nat.div (Nat.add (Nat.mul Q qHi) 1099511627775) 1099511627776) pl ph
          (Nat.add nl (Nat.div (Nat.mul P (digit (Nat.sub m 128) sineLow)) (Nat.mul k k)))
          (Nat.add nh (Nat.div (Nat.add (Nat.mul Q (digit (Nat.sub m 128) sineHigh))
            (Nat.sub (Nat.mul k k) 1)) (Nat.mul k k))))
        (ih (Nat.succ k) (Nat.div (Nat.mul P qLo) 1099511627776)
          (Nat.div (Nat.add (Nat.mul Q qHi) 1099511627775) 1099511627776)
          (Nat.add pl (Nat.div (Nat.mul P (digit m sineLow)) (Nat.mul k k)))
          (Nat.add ph (Nat.div (Nat.add (Nat.mul Q (digit m sineHigh))
            (Nat.sub (Nat.mul k k) 1)) (Nat.mul k k))) nl nh)
        (Nat.ble m 128)) n

/-- The number of terms summed. -/
def numTerms (i j : ℕ) : ℕ :=
  if j = 0 then 340 else (70 - 4 * Nat.log2 i) / j + 6 - j / 9

/-- The test of an entry against a partial sum up to `K - 1` and the tail; the literals are
`2 π² 10 ^ 18` and `2 π 10 ^ 18 · 2 ^ 40` with `π` rounded up or down at the ninth place, and the
operations are the raw ones, which cost the kernel less. -/
def seriesTest (i j K Q pl ph nl nh : ℕ) : Bool :=
  let d := Nat.mul i (Nat.mul K K)
  let E := Nat.div (Nat.add (Nat.mul Q 137438953472) (Nat.sub d 1)) d
  let c := Nat.mul (Nat.mul (Nat.sub 128 i) j) 72057594037927936
  Nat.ble (Nat.add (Nat.mul 19739208807333527432 c) (Nat.mul (Nat.add ph E) 1000000000000000000))
      (Nat.add (Nat.mul 6908435303418304659456000000000 (up i j))
        (Nat.mul nl 1000000000000000000)) &&
    Nat.ble (Nat.add (Nat.mul 6908435305617327915008000000000 (Nat.sub (up i j) slack))
        (Nat.mul (Nat.add nh E) 1000000000000000000))
      (Nat.add (Nat.mul 19739208794767156818 c) (Nat.mul pl 1000000000000000000))

/-- The test of an entry. -/
noncomputable def cellTest (i j : ℕ) : Bool :=
  if i = 0 then
    decide (3141592654 * j * 1073741824 ≤ up i j * 128000000000) &&
      decide ((up i j - slack) * 128000000000 ≤ 3141592653 * j * 1073741824)
  else if i = 128 then decide (up i j ≤ slack)
  else if j = 0 ∧ (i < 48 ∨ 102 < i) then
    decide ((GridTable.lobValue i).2 ≤ up i j) &&
      decide ((up i j : ℤ) - slack ≤ (GridTable.lobValue i).1)
  else
    natForce (expLow j) fun qLo => natForce (expHigh j) fun qHi =>
    seriesScan i qLo qHi (seriesTest i j (numTerms i j + 1)) (numTerms i j) 1 qLo qHi 0 0 0 0

theorem cellTest_all :
    ((List.range 129).all fun i => (List.range 41).all fun j => cellTest i j) = true := by
  decide +kernel

/-! ### The tests are sound -/

/-- Bounds of the first step of the powers. -/
theorem exp_step_bounds :
    (996696803641 : ℝ) ≤ Real.exp (-(π / 32)) * 2 ^ 40 ∧
      Real.exp (-(π / 32)) * 2 ^ 40 ≤ 996696803642 := by
  have h₀ := Real.pi_gt_d20
  have h₁ := Real.pi_lt_d20
  constructor
  · have h := abs_le.1 (Real.exp_bound (x := -(314159265358979323847 / 3200000000000000000000))
      (by norm_num [abs_le]) (show 0 < 12 by norm_num))
    have hb : Real.exp (-(314159265358979323847 / 3200000000000000000000)) ≤
        Real.exp (-(π / 32)) := Real.exp_le_exp.2 (by linarith)
    have hs : (996696803641 : ℝ) / 2 ^ 40 ≤
        (∑ m ∈ Finset.range 12, (-(314159265358979323847 / 3200000000000000000000) : ℝ) ^ m /
        (m.factorial : ℝ)) -
        |(-(314159265358979323847 / 3200000000000000000000) : ℝ)| ^ 12 *
        (((12 : ℕ).succ : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    push_cast at h hs
    rw [← div_le_iff₀ (by norm_num)]
    linarith [h.1]
  · have h := abs_le.1 (Real.exp_bound (x := -(314159265358979323846 / 3200000000000000000000))
      (by norm_num [abs_le]) (show 0 < 12 by norm_num))
    have hb : Real.exp (-(π / 32)) ≤
        Real.exp (-(314159265358979323846 / 3200000000000000000000)) :=
      Real.exp_le_exp.2 (by linarith)
    have hs : (∑ m ∈ Finset.range 12, (-(314159265358979323846 / 3200000000000000000000) : ℝ) ^ m /
        (m.factorial : ℝ)) +
        |(-(314159265358979323846 / 3200000000000000000000) : ℝ)| ^ 12 *
        (((12 : ℕ).succ : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) ≤
        (996696803642 : ℝ) / 2 ^ 40 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    push_cast at h hs
    rw [← le_div_iff₀ (by norm_num)]
    linarith [h.2]

theorem mul_div_le_of_le {a c : ℕ} {x y : ℝ} (ha : (a : ℝ) ≤ x * 2 ^ 40) (hc : (c : ℝ) ≤ y * 2 ^ 40)
    (hx : 0 ≤ x) : ((a * c / 1099511627776 : ℕ) : ℝ) ≤ x * y * 2 ^ 40 := by
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  push_cast
  linarith [mul_le_mul ha hc (Nat.cast_nonneg c) (mul_nonneg hx (by norm_num))]

theorem le_ceil_div (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (((n + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.2 hd)]
  have h := Nat.div_add_mod (n + (d - 1)) d
  have h' := Nat.mod_lt (n + (d - 1)) hd
  rw [Nat.mul_comm] at h
  exact_mod_cast (show n ≤ (n + (d - 1)) / d * d by omega)

theorem le_mul_ceil_div_of_le {a c : ℕ} {x y : ℝ} (ha : x * 2 ^ 40 ≤ a) (hc : y * 2 ^ 40 ≤ c)
    (hy : 0 ≤ y) :
    x * y * 2 ^ 40 ≤ (((a * c + 1099511627775) / 1099511627776 : ℕ) : ℝ) := by
  refine le_trans ?_ (le_ceil_div (a * c) 1099511627776 (by norm_num))
  rw [le_div_iff₀ (by norm_num)]
  push_cast
  linarith [mul_le_mul ha hc (mul_nonneg hy (by norm_num)) (Nat.cast_nonneg a)]

theorem exp_bounds : ∀ j : ℕ, (expLow j : ℝ) ≤ Real.exp (-(π / 32)) ^ j * 2 ^ 40 ∧
    Real.exp (-(π / 32)) ^ j * 2 ^ 40 ≤ expHigh j
  | 0 => by norm_num [expLow, expHigh]
  | j + 1 => by
    obtain ⟨h₁, h₂⟩ := exp_bounds j
    rw [pow_succ]
    exact ⟨mul_div_le_of_le h₁ (c := 996696803641) (by exact_mod_cast exp_step_bounds.1)
        (by positivity),
      le_mul_ceil_div_of_le h₂ (c := 996696803642) (by exact_mod_cast exp_step_bounds.2)
        (by positivity)⟩

theorem sineTable_bound : ∀ r < 129, (GridTable.sinValue r).1.toNat < 2 ^ digitSize ∧
    (GridTable.sinValue r).2.toNat < 2 ^ digitSize ∧ 0 ≤ (GridTable.sinValue r).1 := by
  decide +kernel

/-- The enclosures of the sines. -/
theorem sine_mem {r : ℕ} (hr : r ≤ 128) :
    (digit r sineLow : ℝ) ≤ Real.sin (π * r / 128) * 2 ^ 30 ∧
      Real.sin (π * r / 128) * 2 ^ 30 ≤ digit r sineHigh := by
  obtain ⟨h₁, h₂⟩ := GridTable.sinValue_mem hr
  obtain ⟨-, -, h₀⟩ := sineTable_bound r (by omega)
  rw [show ((GridTable.unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [GridTable.unit]] at h₁ h₂
  rw [sineLow, sineHigh, digit_pack (fun k hk => (sineTable_bound k hk).1) (by omega),
    digit_pack (fun k hk => (sineTable_bound k hk).2.1) (by omega)]
  have h0' : (0 : ℝ) ≤ (GridTable.sinValue r).1 := Int.cast_nonneg h₀
  constructor
  · refine le_trans (le_of_eq ?_) h₁
    exact_mod_cast Int.toNat_of_nonneg h₀
  · refine h₂.trans (le_of_eq ?_)
    have : 0 ≤ (GridTable.sinValue r).2 := Int.cast_nonneg_iff.1 ((h0'.trans h₁).trans h₂)
    exact_mod_cast (Int.toNat_of_nonneg this).symm

theorem seriesScan_succ (i qLo qHi : ℕ) (cont : SumCont) (n k P Q pl ph nl nh : ℕ) :
    seriesScan i qLo qHi cont (n + 1) k P Q pl ph nl nh =
      Bool.rec
        (seriesScan i qLo qHi cont n (k + 1) (P * qLo / 1099511627776)
          ((Q * qHi + 1099511627775) / 1099511627776) pl ph
          (nl + P * digit (k * i % 256 - 128) sineLow / (k * k))
          (nh + (Q * digit (k * i % 256 - 128) sineHigh + (k * k - 1)) / (k * k)))
        (seriesScan i qLo qHi cont n (k + 1) (P * qLo / 1099511627776)
          ((Q * qHi + 1099511627775) / 1099511627776)
          (pl + P * digit (k * i % 256) sineLow / (k * k))
          (ph + (Q * digit (k * i % 256) sineHigh + (k * k - 1)) / (k * k)) nl nh)
        (Nat.ble (k * i % 256) 128) := by
  unfold seriesScan
  simp only [natForce_eq]
  rfl

/-- A term in units of `1`. -/
noncomputable def seriesTerm (i : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k * Real.sin (2 * π * k * i / 256) / k ^ 2

theorem seriesScan_spec {i qLo qHi : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hLo : (qLo : ℝ) ≤ q * 2 ^ 40)
    (hHi : q * 2 ^ 40 ≤ qHi) (cont : SumCont) :
    ∀ (n k P Q pl ph nl nh : ℕ) (S : ℝ), 1 ≤ k → (P : ℝ) ≤ q ^ k * 2 ^ 40 →
      q ^ k * 2 ^ 40 ≤ Q → (pl : ℝ) - nh ≤ S * 2 ^ 70 → S * 2 ^ 70 ≤ (ph : ℝ) - nl →
      seriesScan i qLo qHi cont n k P Q pl ph nl nh = true →
      ∃ Q' pl' ph' nl' nh' : ℕ, cont Q' pl' ph' nl' nh' = true ∧ q ^ (k + n) * 2 ^ 40 ≤ Q' ∧
        (pl' : ℝ) - nh' ≤ (S + ∑ l ∈ Finset.Ico k (k + n), seriesTerm i q l) * 2 ^ 70 ∧
        (S + ∑ l ∈ Finset.Ico k (k + n), seriesTerm i q l) * 2 ^ 70 ≤ (ph' : ℝ) - nl'
  | 0, k, P, Q, pl, ph, nl, nh, S, _, _, hQ, h₁, h₂, h =>
    ⟨Q, pl, ph, nl, nh, h, hQ, by simpa using h₁, by simpa using h₂⟩
  | n + 1, k, P, Q, pl, ph, nl, nh, S, hk, hP, hQ, h₁, h₂, h => by
    rw [seriesScan_succ] at h
    have hk' : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    have hP' := mul_div_le_of_le hP hLo (pow_nonneg hq₀ k)
    have hQ' := le_mul_ceil_div_of_le hQ hHi hq₀
    rw [← pow_succ] at hP' hQ'
    rw [show k + (n + 1) = k + 1 + n by ring, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      ← add_assoc S]
    set m := k * i % 256 with hm
    set r := if m ≤ 128 then m else m - 128 with hr
    have hr' : r ≤ 128 := by
      have := Nat.mod_lt (k * i) (show 0 < 256 by norm_num)
      rw [hr]; split_ifs <;> omega
    obtain ⟨hs₁, hs₂⟩ := sine_mem hr'
    have hsin : Real.sin (2 * π * k * i / 256) = if m ≤ 128 then Real.sin (π * r / 128) else
        -Real.sin (π * r / 128) := by
      have e : (k : ℝ) * i = 256 * ((k * i / 256 : ℕ) : ℝ) + m := by
        exact_mod_cast (Nat.div_add_mod (k * i) 256).symm
      rw [show 2 * π * k * i / 256 = π * m / 128 + ((k * i / 256 : ℕ) : ℝ) * (2 * π) by
        rw [mul_assoc _ (k : ℝ), e]; ring, Real.sin_add_nat_mul_two_pi]
      split_ifs with hle
      · rw [hr, if_pos hle]
      · rw [hr, if_neg hle, Nat.cast_sub (by omega), ← Real.sin_add_pi]
        congr 1
        push_cast
        ring
    set lo := P * digit r sineLow / (k * k) with hlo
    set hi := (Q * digit r sineHigh + (k * k - 1)) / (k * k) with hhi
    set v := q ^ k * Real.sin (π * r / 128) / (k : ℝ) ^ 2 * 2 ^ 70 with hv
    have hs0 : 0 ≤ Real.sin (π * r / 128) * 2 ^ 30 := (Nat.cast_nonneg _).trans hs₁
    have hlo' : (lo : ℝ) ≤ v := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [hv, ← pow_two, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk']
      refine (mul_le_mul hP hs₁ (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hhi' : v ≤ hi := by
      refine le_trans ?_ (le_ceil_div _ _ (by positivity))
      push_cast
      rw [hv, ← pow_two, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk']
      refine le_trans (le_of_eq ?_) (mul_le_mul hQ hs₂ hs0 (Nat.cast_nonneg _))
      ring
    rcases hb : Nat.ble m 128 with _ | _ <;> rw [hb] at h
    · have hle : ¬m ≤ 128 := fun h' => by simp [Nat.ble_eq_true_of_le h'] at hb
      rw [hr, if_neg hle] at hlo hhi
      rw [if_neg hle] at hsin
      refine seriesScan_spec hq₀ hLo hHi cont n (k + 1) _ _ pl ph (nl + lo) (nh + hi)
        (S + seriesTerm i q k) (by omega) hP' hQ' ?_ ?_ (by rw [hlo, hhi]; exact h)
      all_goals
        have e : seriesTerm i q k * 2 ^ 70 = -v := by rw [seriesTerm, hsin, hv]; ring
        push_cast
        linarith
    · have hle : m ≤ 128 := Nat.le_of_ble_eq_true hb
      rw [hr, if_pos hle] at hlo hhi
      rw [if_pos hle] at hsin
      refine seriesScan_spec hq₀ hLo hHi cont n (k + 1) _ _ (pl + lo) (ph + hi) nl nh
        (S + seriesTerm i q k) (by omega) hP' hQ' ?_ ?_ (by rw [hlo, hhi]; exact h)
      all_goals
        have e : seriesTerm i q k * 2 ^ 70 = v := by rw [seriesTerm, hsin, hv]
        push_cast
        linarith

/-- The series test gives the bounds. -/
theorem seriesTest_sound {i j K Q pl ph nl nh : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 127) (hK : 0 < K)
    (hQ : Real.exp (-(π / 32)) ^ (j * K) * 2 ^ 40 ≤ Q)
    (hlo : (pl : ℝ) - nh ≤
      (∑ l ∈ Finset.Ico 1 K, seriesTerm i (Real.exp (-(π / 32)) ^ j) l) * 2 ^ 70)
    (hhi : (∑ l ∈ Finset.Ico 1 K, seriesTerm i (Real.exp (-(π / 32)) ^ j) l) * 2 ^ 70 ≤
      (ph : ℝ) - nl)
    (h : seriesTest i j K Q pl ph nl nh = true) :
    termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 ≤ up i j ∧
      (up i j : ℝ) - slack ≤ termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 := by
  set E := (Q * 137438953472 + (i * (K * K) - 1)) / (i * (K * K)) with hE
  simp only [seriesTest, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Bool.and_eq_true, Nat.ble_eq] at h
  rw [show Nat.div (Q * 137438953472 + (i * (K * K) - 1)) (i * (K * K)) = E from rfl] at h
  obtain ⟨h₁, h₂⟩ := h
  have h₁' := (Nat.cast_le (α := ℝ)).2 h₁
  have h₂' := (Nat.cast_le (α := ℝ)).2 h₂
  push_cast [Nat.cast_sub (show i ≤ 128 by omega)] at h₁' h₂'
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiR' : (i : ℝ) ≤ 127 := by exact_mod_cast hi'
  set a : ℝ := (i : ℝ) / 256 with ha
  have hq : Real.exp (-(2 * π * ((j : ℝ) / 64))) = Real.exp (-(π / 32)) ^ j := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have htail := abs_le.1 (abs_termHeight_sub_sum_le (a := a) (b := (j : ℝ) / 64)
    ⟨by positivity, by rw [ha]; linarith⟩ (by positivity) hK)
  have hsin : (i : ℝ) / 128 ≤ Real.sin (π * a) := by
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left (show a ≤ 1 / 2 by linarith) Real.pi_pos.le]))
    rw [ha]; field_simp; ring
  have hsum : ∑ k ∈ Finset.range K, heightMode a ((j : ℝ) / 64) k =
      (∑ l ∈ Finset.Ico 1 K, seriesTerm i (Real.exp (-(π / 32)) ^ j) l) / (2 * π) := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico hK,
      Finset.sum_insert (by simp), Finset.sum_div]
    simp only [heightMode, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, div_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hq, seriesTerm, ha, show 2 * π * (l : ℝ) * (i : ℝ) / 256 = 2 * π * l * (i / 256) by ring]
    field_simp
  rw [hsum, hq, ← pow_mul] at htail
  set τ := Real.exp (-(π / 32)) ^ (j * K) / (2 * π * (K : ℝ) ^ 2 * Real.sin (π * a))
  have hτ : τ * (2 * π * 2 ^ 70) ≤ E := by
    refine le_trans ?_ (le_ceil_div (Q * 137438953472) (i * (K * K)) (by positivity))
    push_cast
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    calc τ * (2 * π * 2 ^ 70) = Real.exp (-(π / 32)) ^ (j * K) * 2 ^ 40 * 2 ^ 30 /
          ((K : ℝ) ^ 2 * Real.sin (π * a)) := by simp only [τ]; field_simp
      _ ≤ Q * 2 ^ 30 / ((K : ℝ) ^ 2 * ((i : ℝ) / 128)) := by gcongr
      _ = _ := by field_simp; ring
  set S₀ := ∑ l ∈ Finset.Ico 1 K, seriesTerm i (Real.exp (-(π / 32)) ^ j) l
  set T := termHeight a ((j : ℝ) / 64)
  set c : ℝ := (128 - (i : ℝ)) * j * 72057594037927936 with hc
  have hc0 : 0 ≤ c := hc ▸
    mul_nonneg (mul_nonneg (sub_nonneg.2 (by linarith)) (Nat.cast_nonneg j)) (by norm_num)
  have hπ₀ : (3141592653 : ℝ) ≤ π * 1000000000 := by linarith [Real.pi_gt_d20]
  have hπ₁ : π * 1000000000 ≤ (3141592654 : ℝ) := by linarith [Real.pi_lt_d20]
  have hY : 2 * π ^ 2 * c + S₀ * 2 ^ 70 =
      (π * (1 / 2 - a) * ((j : ℝ) / 64) + S₀ / (2 * π)) * (2 * π * 2 ^ 70) := by
    rw [hc, ha]; field_simp; ring
  have h2π : (0 : ℝ) < 2 * π * 2 ^ 70 := by positivity
  have hT₁ : T * (2 * π * 2 ^ 70) ≤ 2 * π ^ 2 * c + ((ph : ℝ) - nl) + E := by
    linarith [mul_le_mul_of_nonneg_right htail.2 h2π.le]
  have hT₂ : 2 * π ^ 2 * c + ((pl : ℝ) - nh) - E ≤ T * (2 * π * 2 ^ 70) := by
    linarith [mul_le_mul_of_nonneg_right htail.1 h2π.le]
  constructor
  · refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * π * 2 ^ 40 * 10 ^ 18 by positivity)
    have e₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hπ₁ 2) hc0
    have e₂ := mul_le_mul_of_nonneg_right hπ₀ (Nat.cast_nonneg (α := ℝ) (up i j))
    linarith
  · refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * π * 2 ^ 40 * 10 ^ 18 by positivity)
    have e₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hπ₀ 2) hc0
    have e₂ := mul_le_mul_of_nonneg_right hπ₁ (Nat.cast_nonneg (α := ℝ) (up i j - slack))
    have e₃ : (up i j : ℝ) - slack ≤ ((up i j - slack : ℕ) : ℝ) := by
      rcases le_total slack (up i j) with hs | hs
      · rw [Nat.cast_sub hs]
      · rw [Nat.sub_eq_zero_of_le hs, Nat.cast_zero, sub_nonpos]
        exact_mod_cast hs
    have e₄ := mul_le_mul_of_nonneg_left e₃
      (show (0 : ℝ) ≤ 2 * π * 1000000000 ^ 2 * 2 ^ 40 by positivity)
    linarith

theorem termHeight_origin (j : ℕ) :
    termHeight 0 ((j : ℝ) / 64) * 2 ^ 30 = π * j * 2 ^ 30 / 128 := by
  rw [termHeight, mul_zero, WRT.FigureEightAsymptotics.height_zero_left,
    abs_of_nonneg (by positivity)]
  field_simp
  ring

/-- An entry passes its test. -/
theorem cellTest_eq {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) : cellTest i j = true :=
  List.all_eq_true.1 (List.all_eq_true.1 cellTest_all i (List.mem_range.2 (by omega))) j
    (List.mem_range.2 (by omega))

/-- **The entries bound the height.** -/
theorem bounds {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) :
    termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 ≤ up i j ∧
      (up i j : ℝ) - slack ≤ termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 := by
  have h := cellTest_eq hi hj
  rw [cellTest] at h
  split_ifs at h with h0 h128 hlob
  · subst h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ := (Nat.cast_le (α := ℝ)).2 h.1
    have h₂ := (Nat.cast_le (α := ℝ)).2 h.2
    push_cast at h₁ h₂
    rw [Nat.cast_zero, zero_div, termHeight_origin]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hj0]
    · have e : (up 0 j : ℝ) - slack ≤ ((up 0 j - slack : ℕ) : ℝ) := by
        rcases le_total slack (up 0 j) with hs | hs
        · rw [Nat.cast_sub hs]
        · rw [Nat.sub_eq_zero_of_le hs, Nat.cast_zero, sub_nonpos]
          exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hj0]
  · subst h128
    simp only [decide_eq_true_eq] at h
    have h' : (up 128 j : ℝ) ≤ slack := Nat.cast_le.2 h
    have hz := termHeight_one_sub (a := 1 / 2) (by norm_num) ((j : ℝ) / 64)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hz
    rw [show ((128 : ℕ) : ℝ) / 256 = 1 / 2 by norm_num,
      show termHeight (1 / 2) ((j : ℝ) / 64) = 0 by linarith, zero_mul]
    exact ⟨Nat.cast_nonneg _, by linarith⟩
  · obtain ⟨rfl, -⟩ := hlob
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨g₁, g₂⟩ := GridTable.lobValue_mem (i := i) (by omega)
    rw [show ((GridTable.unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [GridTable.unit]] at g₁ g₂
    rw [Nat.cast_zero, zero_div, termHeight_zero_right, ← mul_div_assoc π]
    have h₁ := (Int.cast_le (R := ℝ)).2 h.1
    have h₂ := (Int.cast_le (R := ℝ)).2 h.2
    push_cast at h₁ h₂
    exact ⟨g₂.trans h₁, h₂.trans g₁⟩
  · rw [natForce_eq, natForce_eq] at h
    set q := Real.exp (-(π / 32)) ^ j with hq
    obtain ⟨hl, hh⟩ := exp_bounds j
    obtain ⟨Q, pl, ph, nl, nh, ht, hQ, hlo, hhi⟩ := seriesScan_spec (q := q) (i := i)
      (by positivity) hl hh _ _ 1 _ _ 0 0 0 0 0 le_rfl (by rwa [pow_one]) (by rwa [pow_one])
      (by simp) (by simp) h
    rw [zero_add] at hlo hhi
    rw [add_comm 1] at hQ hlo hhi
    rw [hq, ← pow_mul] at hQ
    exact seriesTest_sound (by omega) (by omega) (Nat.succ_pos _) hQ hlo hhi ht

/-- An entry bounds the height from above. -/
theorem le_up {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) :
    termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 ≤ up i j :=
  (bounds hi hj).1

/-- An entry exceeds the height by at most the slack. -/
theorem sub_slack_le {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) :
    (up i j : ℝ) - slack ≤ termHeight ((i : ℝ) / 256) ((j : ℝ) / 64) * 2 ^ 30 :=
  (bounds hi hj).2


end HeightTable

end VolumeConjecture.ModularityAux
