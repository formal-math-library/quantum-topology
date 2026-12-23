import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Curvature
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.UpperRate

/-!
# Bounds of the height on the grid

At a grid point `i / 256` the argument of `sin (π (i / 256 + b I))` is found between two
multiples of `π / 256` by comparing cotangents, midpoint and trapezoid sums enclose the height, and
the tangent at `i / 256` gives an affine majorant of the height on an interval of positions.  Values
are in units of `2⁻³⁰`, heights in units of `2⁻²³`, positions in units of `1 / 256`.

## Main definitions

* `VolumeConjecture.Expansion.GridTable.angleUpper`, `angleLower`: bounds of the argument.
* `VolumeConjecture.Expansion.GridTable.heightUpper`, `heightLower`: bounds of the height.
* `VolumeConjecture.Expansion.GridTable.heightLine`: an affine majorant of the height.

## Main results

* `VolumeConjecture.Expansion.GridTable.le_angleUpper`, `angleLower_le`
* `VolumeConjecture.Expansion.GridTable.le_heightUpper`, `heightLower_le`
* `VolumeConjecture.Expansion.GridTable.heightLine_spec`
-/



open Set
open scoped Real

namespace VolumeConjecture.Expansion.GridTable

/-! ### The argument of the sine -/

/-- The least number below `lo + 2 ^ k` that passes an upward closed test, or the end. -/
def searchLeast (t : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k + 1, lo => if t (lo + 2 ^ k - 1) then searchLeast t k lo else searchLeast t k (lo + 2 ^ k)

/-- A test that `π j / 256` is at least the argument, `e` bounding the height term from above. -/
def aboveTest (i : ℕ) (e : ℤ) (j : ℕ) : Bool :=
  decide (0 ≤ e ∧ j < 128 ∧ 0 ≤ (cotValue (128 - j)).1 ∧
    (cotValue i).2 ^ 2 * (e * 3141592654) ≤
      (cotValue (128 - j)).1 ^ 2 * (e * 3141592654 + 2 * 1000000000 * unit))

/-- A test that `π j / 256` is at most the argument, `e` bounding the height term from below. -/
def belowTest (i : ℕ) (e : ℤ) (j : ℕ) : Bool :=
  decide (0 ≤ e ∧ j < 128 ∧ 0 ≤ (cotValue i).1 ∧
    (cotValue (128 - j)).2 ^ 2 * (e * 3141592653 + 2 * 1000000000 * unit) ≤
      (cotValue i).1 ^ 2 * (e * 3141592653))

/-- A bound from above of `arg sin (π i / 256 + π b I)` for `0 ≤ b ≤ w / 2 ^ 23`. -/
def angleUpper (i w : ℕ) : Option ℤ :=
  if 0 < i ∧ i < 128 then
    (heightBounds 0 w).map fun e =>
      let j := searchLeast (aboveTest i e.2) 7 0
      if aboveTest i e.2 j then j * 13176795 else 128 * 13176795
  else none

/-- A bound from below of `arg sin (π i / 256 + π b I)` at `b = w / 2 ^ 23`. -/
def angleLower (i w : ℕ) : Option ℤ :=
  if 0 < i ∧ i < 128 then
    (heightBounds w w).map fun e =>
      let j := searchLeast (fun j => !belowTest i e.1 j) 7 0 - 1
      if belowTest i e.1 j then j * 13176794 else 0
  else none

variable {i w n : ℕ} {b : ℝ} {v : ℤ}

/-- The cotangent term of the complementary grid point is `π` times a tangent. -/
theorem cot_term_compl {j : ℕ} (hj : j ≤ 128) :
    π * Real.cos (π * (128 - j : ℕ) / 256) / Real.sin (π * (128 - j : ℕ) / 256) =
      π * Real.tan (π * j / 256) := by
  rw [Nat.cast_sub hj, Real.tan_eq_sin_div_cos, show π * (((128 : ℕ) : ℝ) - j) / 256 =
    π / 2 - π * j / 256 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    mul_div_assoc]

/-- The square of the hyperbolic tangent through the height term. -/
theorem tanh_sq (b : ℝ) :
    Real.tanh (π * b) ^ 2 = π * heightTerm b / (π * heightTerm b + 2) := by
  have h : π * heightTerm b = 2 * Real.sinh (π * b) ^ 2 := by
    rw [heightTerm, mul_div_cancel₀ _ Real.pi_ne_zero, show 2 * π * b = 2 * (π * b) by ring,
      Real.cosh_two_mul, Real.cosh_sq]
    ring
  rw [h, Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq]
  field_simp

theorem mem_Ioo_pi_mul_div (hi : 0 < i) (hi' : i < 128) :
    π * (i : ℝ) / 256 ∈ Ioo 0 (π / 2) := by
  have : (i : ℝ) < 128 := by exact_mod_cast hi'
  exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩

/-- The argument of the sine on the grid. -/
theorem arg_sin_grid (hi : 0 < i) (hi' : i < 128) (b : ℝ) :
    Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) + (π * b : ℝ) * Complex.I)) =
      Real.arctan
        (π * Real.cos (π * i / 256) / Real.sin (π * i / 256) * Real.tanh (π * b) / π) := by
  rw [← mul_div_assoc π (i : ℝ) 256, WRT.FigureEightAsymptotics.arg_sin_eq_arctan
    (mem_Ioo_pi_mul_div hi hi').1 (by linarith [(mem_Ioo_pi_mul_div hi hi').2, Real.pi_pos])]
  congr 1
  field_simp

theorem tanh_nonneg (hb : 0 ≤ b) : 0 ≤ Real.tanh (π * b) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg Real.pi_pos.le hb)) (Real.cosh_pos _).le

theorem cot_term_grid_nonneg (hi : 0 < i) (hi' : i ≤ 128) :
    0 ≤ π * Real.cos (π * i / 256) / Real.sin (π * i / 256) := by
  have h : (i : ℝ) ≤ 128 := by exact_mod_cast hi'
  have := cot_term_nonneg (x := (i : ℝ) / 256) (by positivity) (by linarith)
  rwa [mul_div_assoc π (i : ℝ) 256]

/-- The product `K P / (P + N)` increases with `K` and `P`. -/
theorem mul_div_add_le {K K' P Q N : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ K') (hP : 0 ≤ P) (hPQ : P ≤ Q)
    (hN : 0 < N) : K * P / (P + N) ≤ K' * Q / (Q + N) := by
  have hK' := hK0.trans hK
  have hQ := hP.trans hPQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hK hPQ hP hK') hN.le,
    mul_le_mul_of_nonneg_right hK (mul_nonneg hP hQ)]

/-- The bound from above holds for smaller imaginary parts. -/
theorem arg_sin_le_angleUpper (h : angleUpper i w = some v) (hb : 0 ≤ b)
    (hw : b * heightUnit ≤ w) :
    Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) + (π * b : ℝ) * Complex.I)) * unit ≤
      v := by
  rw [angleUpper] at h
  split_ifs at h with hi
  obtain ⟨hi, hi'⟩ := hi
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [arg_sin_grid hi hi' b]
  set x := π * Real.cos (π * i / 256) / Real.sin (π * i / 256) * Real.tanh (π * b) / π with hx
  have hU : (0 : ℝ) < (unit : ℕ) := by simp [unit]
  have hstep : π * (unit : ℕ) / 256 ≤ 13176795 := by
    rw [show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]]
    nlinarith [Real.pi_lt_d20]
  simp only
  split_ifs with hj
  swap
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (Real.arctan_lt_pi_div_two x).le hU.le]
  generalize searchLeast (aboveTest i e.2) 7 0 = j at hj ⊢
  simp only [aboveTest, decide_eq_true_eq] at hj
  obtain ⟨he0, hj128, hc0, hle⟩ := hj
  obtain ⟨⟨-, hE⟩, -⟩ := heightBounds_mem he (y := b) (by rw [Nat.cast_zero]; positivity)
    (by rwa [abs_of_nonneg hb])
  obtain ⟨-, hk⟩ := cotValue_mem hi hi'.le
  obtain ⟨hk', -⟩ := cotValue_mem (i := 128 - j) (by omega) (by omega)
  rw [cot_term_compl hj128.le] at hk'
  have hjr : (j : ℝ) < 128 := by exact_mod_cast hj128
  have ht0 : 0 ≤ Real.tan (π * j / 256) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (by positivity) (by nlinarith [Real.pi_pos])
  set k := π * Real.cos (π * i / 256) / Real.sin (π * i / 256)
  set N : ℝ := 2 * 1000000000 * (unit : ℕ)
  set P := π * heightTerm b * (1000000000 * (unit : ℕ))
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg Real.pi_pos.le (heightTerm_nonneg b)) (by positivity)
  have hPQ : P ≤ (e.2 : ℝ) * 3141592654 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show π * 1000000000 ≤ 3141592654 by nlinarith [Real.pi_lt_d20])
      (mul_nonneg (heightTerm_nonneg b) hU.le)]
  have hN : 0 < N := by positivity
  have hxt : x ≤ Real.tan (π * j / 256) := by
    have hT := tanh_nonneg hb
    have hc : 0 ≤ k := cot_term_grid_nonneg hi hi'.le
    rw [hx, div_le_iff₀ Real.pi_pos, ← mul_le_mul_iff_of_pos_right hU, mul_comm _ π]
    refine pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero |>.1 ?_
    calc (k * Real.tanh (π * b) * (unit : ℕ)) ^ 2 = (k * (unit : ℕ)) ^ 2 * P / (P + N) := by
          rw [mul_right_comm, mul_pow, tanh_sq]
          simp only [P, N]
          field_simp
      _ ≤ ((cotValue i).2 : ℝ) ^ 2 * ((e.2 : ℝ) * 3141592654) / ((e.2 : ℝ) * 3141592654 + N) :=
          mul_div_add_le (sq_nonneg _) (pow_le_pow_left₀ (mul_nonneg hc hU.le) hk 2) hP hPQ hN
      _ ≤ ((cotValue (128 - j)).1 : ℝ) ^ 2 := by
          rw [div_le_iff₀ (by linarith [hP.trans hPQ])]
          simp only [N]
          exact_mod_cast hle
      _ ≤ _ := pow_le_pow_left₀ (by exact_mod_cast hc0) hk' 2
  have harc : Real.arctan x ≤ π * j / 256 := by
    rw [← Real.arctan_tan (x := π * j / 256)
      (lt_of_lt_of_le (neg_neg_of_pos (half_pos Real.pi_pos)) (by positivity))
      (by nlinarith [Real.pi_pos])]
    exact Real.arctan_mono hxt
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right harc hU.le,
    mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) j)]

/-- The bound from above holds. -/
theorem le_angleUpper (h : angleUpper i w = some v) :
    Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) +
      (π * ((w : ℝ) / 2 ^ 23) : ℝ) * Complex.I)) * unit ≤ v :=
  arg_sin_le_angleUpper h (by positivity) (by norm_num [heightUnit])

/-- The bound from below holds. -/
theorem angleLower_le (h : angleLower i w = some v) :
    (v : ℝ) ≤ Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) +
      (π * ((w : ℝ) / 2 ^ 23) : ℝ) * Complex.I)) * unit := by
  rw [angleLower] at h
  split_ifs at h with hi
  obtain ⟨hi, hi'⟩ := hi
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hH : ((heightUnit : ℕ) : ℝ) = 2 ^ 23 := by norm_num [heightUnit]
  set b : ℝ := (w : ℝ) / 2 ^ 23 with hb'
  have hb : 0 ≤ b := by positivity
  have hbw : |b| * (heightUnit : ℕ) = w := by
    rw [abs_of_nonneg hb, hH, hb', div_mul_cancel₀ _ (by norm_num)]
  rw [arg_sin_grid hi hi' b]
  set x := π * Real.cos (π * i / 256) / Real.sin (π * i / 256) * Real.tanh (π * b) / π with hx
  have hU : (0 : ℝ) < (unit : ℕ) := by simp [unit]
  have hstep : (13176794 : ℝ) ≤ π * (unit : ℕ) / 256 := by
    rw [show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]]
    nlinarith [Real.pi_gt_d20]
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (cot_term_grid_nonneg hi hi'.le) (tanh_nonneg hb))
    Real.pi_pos.le
  simp only
  split_ifs with hj
  swap
  · simpa using mul_nonneg (Real.arctan_nonneg.2 hx0) hU.le
  generalize searchLeast (fun j => !belowTest i e.1 j) 7 0 - 1 = j at hj ⊢
  simp only [belowTest, decide_eq_true_eq] at hj
  obtain ⟨he0, hj128, hc0, hle⟩ := hj
  obtain ⟨⟨hE, -⟩, -⟩ := heightBounds_mem he hbw.ge hbw.le
  obtain ⟨hk, -⟩ := cotValue_mem hi hi'.le
  obtain ⟨-, hk'⟩ := cotValue_mem (i := 128 - j) (by omega) (by omega)
  rw [cot_term_compl hj128.le] at hk'
  have hjr : (j : ℝ) < 128 := by exact_mod_cast hj128
  have ht0 : 0 ≤ Real.tan (π * j / 256) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (by positivity) (by nlinarith [Real.pi_pos])
  set k := π * Real.cos (π * i / 256) / Real.sin (π * i / 256)
  set N : ℝ := 2 * 1000000000 * (unit : ℕ)
  set P := π * heightTerm b * (1000000000 * (unit : ℕ))
  have he1 : (0 : ℝ) ≤ (e.1 : ℝ) * 3141592653 := mul_nonneg (Int.cast_nonneg he0) (by norm_num)
  have hPQ : (e.1 : ℝ) * 3141592653 ≤ P := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 3141592653 ≤ π * 1000000000 by nlinarith [Real.pi_gt_d20])
      (mul_nonneg (heightTerm_nonneg b) hU.le)]
  have hN : 0 < N := by positivity
  have hxt : Real.tan (π * j / 256) ≤ x := by
    have hc : 0 ≤ k := cot_term_grid_nonneg hi hi'.le
    have hT := tanh_nonneg hb
    rw [hx, le_div_iff₀ Real.pi_pos, ← mul_le_mul_iff_of_pos_right hU, mul_comm _ π]
    refine pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero |>.1 ?_
    calc (π * Real.tan (π * j / 256) * (unit : ℕ)) ^ 2 ≤ ((cotValue (128 - j)).2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk' 2
      _ ≤ ((cotValue i).1 : ℝ) ^ 2 * ((e.1 : ℝ) * 3141592653) /
            ((e.1 : ℝ) * 3141592653 + N) := by
          rw [le_div_iff₀ (by linarith)]
          simp only [N]
          exact_mod_cast hle
      _ ≤ (k * (unit : ℕ)) ^ 2 * P / (P + N) :=
          mul_div_add_le (sq_nonneg _) (pow_le_pow_left₀ (Int.cast_nonneg hc0) hk 2) he1 hPQ hN
      _ = _ := by
          rw [mul_right_comm k (Real.tanh _), mul_pow _ (Real.tanh _), tanh_sq]
          simp only [P, N]
          field_simp
  have harc : π * j / 256 ≤ Real.arctan x := by
    rw [← Real.arctan_tan (x := π * j / 256)
      (lt_of_lt_of_le (neg_neg_of_pos (half_pos Real.pi_pos)) (by positivity))
      (by nlinarith [Real.pi_pos])]
    exact Real.arctan_mono hxt
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right harc hU.le,
    mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) j)]

/-! ### The height -/

/-- The end of the `m`-th of `n` pieces of `[0, w]`. -/
def pieceEnd (n w m : ℕ) : ℕ := w * m / n

/-- The sum of the first `m` of `n` midpoint terms. -/
def midpointSum (n i w : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | m + 1 => (midpointSum n i w m).bind fun S =>
      (angleUpper i ((pieceEnd n w m + pieceEnd n w (m + 1) + 1) / 2)).map fun θ =>
        S + ((pieceEnd n w (m + 1) : ℤ) - pieceEnd n w m) * θ

/-- Twice the sum of the first `m` of `n` trapezoid terms. -/
def trapezoidSum (n i w : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | m + 1 => (trapezoidSum n i w m).bind fun S =>
      (angleLower i (pieceEnd n w m)).bind fun θ =>
        (angleLower i (pieceEnd n w (m + 1))).map fun θ' =>
          S + ((pieceEnd n w (m + 1) : ℤ) - pieceEnd n w m) * (θ + θ')

/-- A bound from above of the height at `i / 256` with imaginary part `w / 2 ^ 23`. -/
def heightUpper (i w : ℕ) : Option ℤ :=
  if 0 < i ∧ i < 128 then
    if w = 0 then some (lobValue i).2
    else (midpointSum 2 i w 2).map fun S => (lobValue i).2 - -S / heightUnit
  else none

/-- A bound from below of the height at `i / 256` with imaginary part `w / 2 ^ 23`. -/
def heightLower (i w : ℕ) : Option ℤ :=
  if 0 < i ∧ i < 128 then
    (trapezoidSum 16 i w 16).map fun S => (lobValue i).1 + S / (2 * heightUnit)
  else none

theorem grid_mem_Ioo (hi : 0 < i) (hi' : i < 128) : (i : ℝ) / 256 ∈ Ioo 0 (1 / 2) := by
  have : (i : ℝ) < 128 := by exact_mod_cast hi'
  exact ⟨by positivity, by linarith⟩

theorem pieceEnd_le (n w m : ℕ) : pieceEnd n w m ≤ pieceEnd n w (m + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- On the real line the height at a grid point lies in the table. -/
theorem termHeight_zero_mem (hi' : i < 128) :
    Encloses (lobValue i) (termHeight ((i : ℝ) / 256) 0) := by
  have h := lobValue_mem (i := i) (by omega)
  rwa [termHeight_zero_right, mul_div_assoc'] at *

/-- The height is monotone in the modulus of the imaginary part. -/
theorem termHeight_le_of_abs_le {a c : ℝ} (ha : a ∈ Icc 0 (1 / 2)) (h : |b| ≤ c) :
    termHeight a b ≤ termHeight a c := by
  have hb := abs_le.1 h
  have h' := (convexOn_termHeight ha).le_max_of_mem_Icc (mem_univ (-c)) (mem_univ c)
    ⟨hb.1, hb.2⟩
  rwa [termHeight_neg ⟨ha.1, by linarith [ha.2]⟩, max_self] at h'

/-- The midpoint sum is a bound. -/
theorem termHeight_pieceEnd_le (hi : 0 < i) (hi' : i < 128) :
    ∀ {m} {S : ℤ}, midpointSum n i w m = some S →
    (termHeight ((i : ℝ) / 256) ((pieceEnd n w m : ℝ) / heightUnit) -
      termHeight ((i : ℝ) / 256) 0) * unit * heightUnit ≤ S
  | 0, S, hS => by
    simp only [midpointSum, Option.some_inj] at hS
    simp [pieceEnd, ← hS]
  | m + 1, S, hS => by
    simp only [midpointSum, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hS
    obtain ⟨S₀, hS₀, θ, hθ', rfl⟩ := hS
    have ih := termHeight_pieceEnd_le hi hi' hS₀
    set u := pieceEnd n w m
    set v := pieceEnd n w (m + 1)
    have huv : (u : ℝ) ≤ v := by exact_mod_cast pieceEnd_le n w m
    have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
    have hU : (0 : ℝ) < (unit : ℕ) := by simp [unit]
    set c : ℝ := ((u : ℝ) + v) / 2 / heightUnit with hc
    have hd : 0 ≤ ((v : ℝ) - u) / 2 / heightUnit := by
      have := sub_nonneg.2 huv
      positivity
    have h := termHeight_sub_le_midpoint (c := c) (v := ((v : ℝ) - u) / 2 / heightUnit)
      (grid_mem_Ioo hi hi') hd (by rw [hc]; gcongr; linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)])
    rw [show c + ((v : ℝ) - u) / 2 / heightUnit = v / heightUnit by rw [hc]; ring,
      show c - ((v : ℝ) - u) / 2 / heightUnit = u / heightUnit by rw [hc]; ring] at h
    have hθ := arg_sin_le_angleUpper hθ' (b := c) (by positivity) (by
      rw [hc, div_mul_cancel₀ _ hH.ne']
      have : u + v ≤ 2 * ((u + v + 1) / 2) := by omega
      have : ((u : ℝ) + v) ≤ 2 * (((u + v + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
    have h2 := mul_le_mul_of_nonneg_right h (mul_nonneg hU.le hH.le)
    have h3 := mul_le_mul_of_nonneg_left hθ (sub_nonneg.2 huv)
    push_cast
    have e : 2 * (((v : ℝ) - u) / 2 / heightUnit) *
        Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) + (π * c : ℝ) * Complex.I)) *
        ((unit : ℕ) * (heightUnit : ℕ)) = ((v : ℝ) - u) *
        (Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) + (π * c : ℝ) * Complex.I)) *
          (unit : ℕ)) := by
      field_simp
    linarith

/-- The bound from above of the height holds. -/
theorem le_heightUpper (h : heightUpper i w = some v) :
    termHeight ((i : ℝ) / 256) ((w : ℝ) / 2 ^ 23) * unit ≤ v := by
  rw [heightUpper] at h
  split_ifs at h with hi hw
  · obtain rfl := Option.some_inj.1 h
    simpa [hw] using (termHeight_zero_mem hi.2).2
  obtain ⟨hi, hi'⟩ := hi
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 h
  have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
  have hH' : ((heightUnit : ℕ) : ℝ) = 2 ^ 23 := by norm_num [heightUnit]
  have h := termHeight_pieceEnd_le hi hi' hS
  rw [pieceEnd, Nat.mul_div_cancel _ (by norm_num)] at h
  have h0 := (termHeight_zero_mem hi').2
  have hdiv : ((-S / (heightUnit : ℤ) : ℤ) : ℝ) * (heightUnit : ℕ) ≤ -(S : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-S) (b := (heightUnit : ℤ)) (by simp [heightUnit])
  push_cast
  rw [← hH', ← mul_le_mul_iff_of_pos_right hH]
  nlinarith [mul_le_mul_of_nonneg_right h0 hH.le]

/-- The trapezoid sum is a bound. -/
theorem le_termHeight_pieceEnd (hi : 0 < i) (hi' : i < 128) :
    ∀ {m} {S : ℤ}, trapezoidSum n i w m = some S →
    (S : ℝ) ≤ (termHeight ((i : ℝ) / 256) ((pieceEnd n w m : ℝ) / heightUnit) -
      termHeight ((i : ℝ) / 256) 0) * unit * (2 * heightUnit)
  | 0, S, hS => by
    simp only [trapezoidSum, Option.some_inj] at hS
    simp [pieceEnd, ← hS]
  | m + 1, S, hS => by
    simp only [trapezoidSum, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hS
    obtain ⟨S₀, hS₀, θ, hθ, θ', hθ', rfl⟩ := hS
    have ih := le_termHeight_pieceEnd hi hi' hS₀
    set u := pieceEnd n w m
    set v := pieceEnd n w (m + 1)
    have huv : (u : ℝ) ≤ v := by exact_mod_cast pieceEnd_le n w m
    have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
    have hH' : ((heightUnit : ℕ) : ℝ) = 2 ^ 23 := by norm_num [heightUnit]
    have h := le_termHeight_sub_trapezoid (c := (u : ℝ) / heightUnit) (d := (v : ℝ) / heightUnit)
      (grid_mem_Ioo hi hi') (by positivity) (by gcongr)
    have hu := angleLower_le hθ
    have hv := angleLower_le hθ'
    rw [← hH'] at hu hv
    set A := Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) +
      (π * ((u : ℝ) / heightUnit) : ℝ) * Complex.I))
    set B := Complex.arg (Complex.sin ((π * ((i : ℝ) / 256) : ℝ) +
      (π * ((v : ℝ) / heightUnit) : ℝ) * Complex.I))
    have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (unit : ℕ) * (2 * (heightUnit : ℕ)) by
      positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hu hv) (sub_nonneg.2 huv)
    have e : ((v : ℝ) / heightUnit - (u : ℝ) / heightUnit) * (A + B) / 2 *
        ((unit : ℕ) * (2 * (heightUnit : ℕ))) =
          ((v : ℝ) - u) * (A * (unit : ℕ) + B * (unit : ℕ)) := by
      field_simp
    push_cast
    linarith

/-- The bound from below of the height holds. -/
theorem heightLower_le (h : heightLower i w = some v) :
    (v : ℝ) ≤ termHeight ((i : ℝ) / 256) ((w : ℝ) / 2 ^ 23) * unit := by
  rw [heightLower] at h
  split_ifs at h with hi
  obtain ⟨hi, hi'⟩ := hi
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 h
  have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
  have hH' : ((heightUnit : ℕ) : ℝ) = 2 ^ 23 := by norm_num [heightUnit]
  have h := le_termHeight_pieceEnd hi hi' hS
  rw [pieceEnd, Nat.mul_div_cancel _ (by norm_num)] at h
  have h0 := (termHeight_zero_mem hi').1
  have hdiv : ((S / (2 * (heightUnit : ℤ)) : ℤ) : ℝ) * (2 * (heightUnit : ℕ)) ≤ (S : ℝ) := by
    exact_mod_cast Int.ediv_mul_le S (b := 2 * (heightUnit : ℤ)) (by simp [heightUnit])
  push_cast
  rw [← hH', ← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 * (heightUnit : ℕ) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h0 hH.le]

/-! ### The affine majorant -/

/-- Bounds of a logarithm, first halving large numbers. -/
def logRange : ℕ → ℚ → ℚ × ℚ
  | 0, c => logBounds 12 c
  | k + 1, c =>
    if c ≤ 2 then logBounds 12 c
    else ((logRange k (c / 2)).1 + 6931471803 / 10000000000,
      (logRange k (c / 2)).2 + 6931471808 / 10000000000)

theorem between_logRange : ∀ k {c : ℚ}, 0 < c → Between (logRange k c) (Real.log c)
  | 0, _, hc => between_logBounds 12 hc
  | k + 1, c, hc => by
    rw [logRange]
    split_ifs with h
    · exact between_logBounds 12 hc
    · obtain ⟨h1, h2⟩ := between_logRange k (half_pos hc)
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast [Real.log_div hc' two_ne_zero] at h1 h2
      simp only [Between]
      push_cast
      constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Bounds of `4 (sin² + sinh²)` with denominator `2 ^ 20`, the height term between those of `e`. -/
def modulusBounds (i : ℕ) (e : ℤ × ℤ) : ℚ × ℚ :=
  let l : ℚ := 3141592653 / 1000000000
  let u : ℚ := 3141592654 / 1000000000
  let U : ℚ := unit
  ((⌊(4 * l ^ 2 / (l ^ 2 + ((cotValue i).2 / U) ^ 2) + 2 * l * (e.1 / U)) * 2 ^ 20⌋ : ℚ) / 2 ^ 20,
    (⌈(4 * u ^ 2 / (u ^ 2 + ((max 0 (cotValue i).1 : ℤ) / U) ^ 2) + 2 * u * (e.2 / U)) *
      2 ^ 20⌉ : ℚ) / 2 ^ 20)

/-- The bounds of `4 (sin² + sinh²)` hold. -/
theorem modulusBounds_mem (hi : 0 < i) (hi' : i < 128) {e : ℤ × ℤ} (he : Encloses e (heightTerm b))
    (he0 : 0 ≤ e.1) :
    Between (modulusBounds i e)
      (4 * (Real.sin (π * ((i : ℝ) / 256)) ^ 2 + Real.sinh (π * b) ^ 2)) := by
  have hU : (0 : ℝ) < (unit : ℕ) := by simp [unit]
  set k := π * Real.cos (π * i / 256) / Real.sin (π * i / 256) with hk
  have hk0 : 0 ≤ k := cot_term_grid_nonneg hi hi'.le
  obtain ⟨hk1, hk2⟩ := cotValue_mem hi hi'.le
  rw [← hk] at hk1 hk2
  have hs : 0 < Real.sin (π * i / 256) :=
    Real.sin_pos_of_pos_of_lt_pi (mem_Ioo_pi_mul_div hi hi').1
      (by linarith [(mem_Ioo_pi_mul_div hi hi').2, Real.pi_pos])
  have e1 : 4 * (Real.sin (π * ((i : ℝ) / 256)) ^ 2 + Real.sinh (π * b) ^ 2) =
      4 * π ^ 2 / (π ^ 2 + k ^ 2) + 2 * π * heightTerm b := by
    rw [← mul_div_assoc π (i : ℝ) 256, hk, heightTerm, show 2 * π * b = 2 * (π * b) by ring,
      Real.cosh_two_mul, Real.cosh_sq]
    field_simp
    rw [Real.sin_sq_add_cos_sq]
    ring
  rw [e1]
  set l : ℝ := 3141592653 / 1000000000 with hl
  set u : ℝ := 3141592654 / 1000000000 with hu
  have hlπ : l ≤ π := by rw [hl]; linarith [Real.pi_gt_d20]
  have hπu : π ≤ u := by rw [hu]; linarith [Real.pi_lt_d20]
  have hl0 : (0 : ℝ) < l := by rw [hl]; norm_num
  have frac : ∀ {p p' q q' : ℝ}, 0 < p → p ≤ p' → 0 ≤ q → q ≤ q' →
      4 * p ^ 2 / (p ^ 2 + q' ^ 2) ≤ 4 * p' ^ 2 / (p' ^ 2 + q ^ 2) :=
    fun {p p' q q'} h1 h2 h3 h4 => by
    have := h1.trans_le h2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (pow_le_pow_left₀ h1.le h2 2) (pow_le_pow_left₀ h3 h4 2)
      (sq_nonneg q) (sq_nonneg p')]
  have hE := heightTerm_nonneg b
  simp only [Between, modulusBounds]
  constructor
  · refine le_trans ?_ (add_le_add (frac hl0 hlπ hk0 ((le_div_iff₀ hU).2 hk2))
      (mul_le_mul (mul_le_mul_of_nonneg_left hlπ two_pos.le) ((div_le_iff₀ hU).2 he.1)
        (div_nonneg (Int.cast_nonneg he0) hU.le) Real.two_pi_pos.le))
    push_cast
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (le_of_eq rfl)
    have h := (Rat.cast_le (K := ℝ)).2 (Int.floor_le
      ((4 * (3141592653 / 1000000000 : ℚ) ^ 2 / ((3141592653 / 1000000000) ^ 2 +
        (((cotValue i).2 : ℚ) / (unit : ℕ)) ^ 2) + 2 * (3141592653 / 1000000000) *
          ((e.1 : ℚ) / (unit : ℕ))) * 2 ^ 20))
    push_cast at h
    exact h
  · refine le_trans (add_le_add (frac Real.pi_pos hπu
        (div_nonneg (Int.cast_nonneg (le_max_left _ _)) hU.le)
        ((div_le_iff₀ hU).2 (show ((max 0 (cotValue i).1 : ℤ) : ℝ) ≤ k * (unit : ℕ) by
          push_cast; exact max_le (mul_nonneg hk0 hU.le) hk1)))
      (mul_le_mul (mul_le_mul_of_nonneg_left hπu two_pos.le) ((le_div_iff₀ hU).2 he.2)
        hE (mul_nonneg two_pos.le (hl0.le.trans (hlπ.trans hπu))))) ?_
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have h := (Rat.cast_le (K := ℝ)).2 (Int.le_ceil
      ((4 * (3141592654 / 1000000000 : ℚ) ^ 2 / ((3141592654 / 1000000000) ^ 2 +
        (((max 0 (cotValue i).1 : ℤ) : ℚ) / (unit : ℕ)) ^ 2) + 2 * (3141592654 / 1000000000) *
          ((e.2 : ℚ) / (unit : ℕ))) * 2 ^ 20))
    push_cast at h
    exact h

/-- An affine majorant `g + m a` of the height at positions `a / 256`, `p ≤ a ≤ q`, for imaginary
parts up to `w / 2 ^ 23`, from the tangent at `i / 256`. -/
def heightLine (i w p q : ℕ) : Option (ℤ × ℤ) :=
  if 0 < i ∧ i < 128 ∧ p ≤ q ∧ q ≤ 128 then
    (heightBounds w w).bind fun e => (heightUpper i w).bind fun h =>
      let M := modulusBounds i e
      if 0 < M.1 ∧ 0 < M.2 then
        let σ := ⌊-(logRange 12 M.2).2 * 2 ^ 21⌋
        let τ := ⌈-(logRange 12 M.1).1 * 2 ^ 21⌉
        let d : ℤ := (q : ℤ) - i
        some (h + max (σ * d) (τ * d) - σ * q, σ)
      else none
  else none

/-- **The affine majorant** holds. -/
theorem heightLine_spec {p q : ℕ} {a : ℝ} {gm : ℤ × ℤ} (h : heightLine i w p q = some gm)
    (hp : (p : ℝ) ≤ a) (hq : a ≤ q) (hw : |b| * heightUnit ≤ w) :
    termHeight (a / 256) b * unit ≤ gm.1 + gm.2 * a := by
  rw [heightLine] at h
  split_ifs at h with hi
  obtain ⟨hi, hi', -, hq'⟩ := hi
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split_ifs at h with hM
  obtain rfl := Option.some_inj.1 h
  have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
  set c : ℝ := (w : ℝ) / (heightUnit : ℕ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcw : |c| * (heightUnit : ℕ) = w := by
    rw [abs_of_nonneg hc0, hc, div_mul_cancel₀ _ hH.ne']
  obtain ⟨hE, hE0⟩ := heightBounds_mem he (y := c) hcw.ge hcw.le
  obtain ⟨hM1, hM2⟩ := modulusBounds_mem hi hi' hE hE0
  set M := 4 * (Real.sin (π * ((i : ℝ) / 256)) ^ 2 + Real.sinh (π * c) ^ 2)
  have hM1' : (0 : ℝ) < (modulusBounds i e).1 := by exact_mod_cast hM.1
  have hl1 := (between_logRange 12 hM.1).1
  have hl2 := (between_logRange 12 hM.2).2
  have g1 := Real.log_le_log hM1' hM1
  have g2 := Real.log_le_log (hM1'.trans_le hM1) hM2
  set σ := ⌊-(logRange 12 (modulusBounds i e).2).2 * 2 ^ 21⌋
  set τ := ⌈-(logRange 12 (modulusBounds i e).1).1 * 2 ^ 21⌉
  set s := -Real.log M * 2 ^ 21 with hs
  have hσ : (σ : ℝ) ≤ s := by
    have h := (Rat.cast_le (K := ℝ)).2
      (Int.floor_le (-(logRange 12 (modulusBounds i e).2).2 * 2 ^ 21))
    push_cast at h
    nlinarith
  have hτ : s ≤ (τ : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2
      (Int.le_ceil (-(logRange 12 (modulusBounds i e).1).1 * 2 ^ 21))
    push_cast at h
    nlinarith
  have ha0 : 0 ≤ a := (Nat.cast_nonneg p).trans hp
  have ha' : a / 256 ∈ Icc (0 : ℝ) (1 / 2) := by
    have : (q : ℝ) ≤ 128 := by exact_mod_cast hq'
    exact ⟨by positivity, by linarith⟩
  have hmain : termHeight (a / 256) b * (unit : ℕ) ≤ (u : ℝ) + s * (a - i) := by
    have h1 := termHeight_le_of_abs_le ha' ((le_div_iff₀ hH).2 hw)
    have h2 := termHeight_le_tangent (grid_mem_Ioo hi hi') ha' c
    have h3 := le_heightUpper hu
    rw [show (2 : ℝ) ^ 23 = (heightUnit : ℕ) by norm_num [heightUnit], ← hc] at h3
    rw [show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]] at *
    rw [hs]
    nlinarith
  refine hmain.trans ?_
  push_cast
  have hσ' := mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hσ)
  rcases le_total (0 : ℝ) ((q : ℝ) - i) with hn | hn
  · linarith [mul_le_mul_of_nonneg_right hτ hn,
      le_max_right ((σ : ℝ) * ((q : ℝ) - i)) ((τ : ℝ) * ((q : ℝ) - i))]
  · linarith [mul_le_mul_of_nonpos_right hσ hn,
      le_max_left ((σ : ℝ) * ((q : ℝ) - i)) ((τ : ℝ) * ((q : ℝ) - i))]

end VolumeConjecture.Expansion.GridTable

