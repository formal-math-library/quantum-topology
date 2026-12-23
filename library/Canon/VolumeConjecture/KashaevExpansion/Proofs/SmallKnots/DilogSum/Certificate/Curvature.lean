import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Potential
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Table
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bounds of the curvature on intervals of the grid

With `E = (cosh (2π y) - 1) / π`, `k = π cot (π x)` and `σ = sin (2π x)` the curvature at `x + i y`
is `k σ / (E k + σ)`, increasing in `k` and `σ` and decreasing in `E`.  So the tables bound its
integer multiples on intervals of grid steps.

## Main definitions

* `VolumeConjecture.Expansion.GridTable.curvatureBound`: the bound.
* `VolumeConjecture.Expansion.GridTable.heightBounds`: bounds of `E` for a range of `|y|`.

## Main results

* `VolumeConjecture.Expansion.GridTable.mul_curvature_le`
* `VolumeConjecture.Expansion.GridTable.heightBounds_mem`
-/

open scoped Real
open Canon.FiveTwo (curvature)

namespace VolumeConjecture.Expansion.GridTable

/-! ### The curvature in the three quantities -/

/-- The curvature as a function of the cotangent term, the sine and the height term. -/
noncomputable def combine (k σ E : ℝ) : ℝ := k * σ / (E * k + σ)

theorem combine_le_combine {k k' σ σ' E E' : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (hE : 0 ≤ E)
    (hk' : k ≤ k') (hσ' : σ ≤ σ') (hE' : E ≤ E') (hpos : 0 < E * k' + σ') :
    combine k σ E' ≤ combine k' σ' E := by
  have hk0 := hk.trans hk'
  have hσ0 := hσ.trans hσ'
  have h0 : 0 ≤ E' * k + σ := by have := hE.trans hE'; positivity
  rcases h0.eq_or_lt with h | h
  · rw [combine, ← h, div_zero]
    exact div_nonneg (mul_nonneg hk0 hσ0) hpos.le
  · rw [combine, combine, div_le_div_iff₀ h hpos]
    have h1 := mul_le_mul_of_nonneg_left hk' (mul_nonneg hσ hσ0)
    have h2 := mul_le_mul hσ' hE' hE hσ0
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hk hk0)]

theorem combine_le_left {k σ E : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (hE : 0 ≤ E) :
    combine k σ E ≤ k := by
  rcases (add_nonneg (mul_nonneg hE hk) hσ).eq_or_lt with h | h
  · rw [combine, ← h, div_zero]; exact hk
  · rw [combine, div_le_iff₀ h]; nlinarith [mul_nonneg hk (mul_nonneg hE hk)]

theorem combine_le_div {k σ E : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (hE : 0 < E) :
    combine k σ E ≤ σ / E := by
  rcases (add_nonneg (mul_nonneg hE.le hk) hσ).eq_or_lt with h | h
  · rw [combine, ← h, div_zero]; positivity
  · rw [combine, div_le_div_iff₀ h hE]; nlinarith [mul_nonneg hσ hσ]

theorem combine_nonneg {k σ E : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) (hE : 0 ≤ E) :
    0 ≤ combine k σ E :=
  div_nonneg (mul_nonneg hk hσ) (add_nonneg (mul_nonneg hE hk) hσ)

/-- The height term of the curvature. -/
noncomputable def heightTerm (y : ℝ) : ℝ := (Real.cosh (2 * π * y) - 1) / π

theorem heightTerm_nonneg (y : ℝ) : 0 ≤ heightTerm y :=
  div_nonneg (sub_nonneg.2 (Real.one_le_cosh _)) Real.pi_pos.le

variable {x : ℝ}

theorem cot_term_nonneg (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    0 ≤ π * Real.cos (π * x) / Real.sin (π * x) :=
  div_nonneg (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))

theorem sin_two_pi_mul_nonneg (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    0 ≤ Real.sin (2 * π * x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The curvature in its three quantities. -/
theorem curvature_eq_combine (hx : 0 < x) (hx' : x ≤ 1 / 2) (y : ℝ) :
    curvature x y = combine (π * Real.cos (π * x) / Real.sin (π * x))
      (Real.sin (2 * π * x)) (heightTerm y) := by
  have hs : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (π * x) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsc := Real.sin_sq_add_cos_sq (π * x)
  have hd := Canon.FiveTwo.curvature_den_pos hx (by linarith : x < 1) y
  rw [curvature, combine, heightTerm, show 2 * π * x = 2 * (π * x) by ring,
    Real.sin_two_mul, Real.cos_two_mul']
  rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul'] at hd
  rcases hc.eq_or_lt with h | h
  · simp [← h]
  · have := Real.pi_ne_zero
    have e : (Real.cosh (2 * π * y) - 1) / π * (π * Real.cos (π * x) / Real.sin (π * x)) +
        2 * Real.sin (π * x) * Real.cos (π * x) = Real.cos (π * x) / Real.sin (π * x) *
          (Real.cosh (2 * π * y) - (Real.cos (π * x) ^ 2 - Real.sin (π * x) ^ 2)) := by
      field_simp
      linear_combination hsc
    rw [e]
    field_simp

theorem curvature_nonneg_half (hx : 0 < x) (hx' : x ≤ 1 / 2) (y : ℝ) : 0 ≤ curvature x y := by
  rw [curvature_eq_combine hx hx']
  exact combine_nonneg (cot_term_nonneg hx hx') (sin_two_pi_mul_nonneg hx hx')
    (heightTerm_nonneg y)

theorem cot_term_le {x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') (hx' : x' ≤ 1 / 2) :
    π * Real.cos (π * x') / Real.sin (π * x') ≤ π * Real.cos (π * x) / Real.sin (π * x) := by
  have h1 : π * x ≤ π * x' := mul_le_mul_of_nonneg_left hxx Real.pi_pos.le
  have h2 : π * x' ≤ π / 2 := by nlinarith [Real.pi_pos]
  have h3 : 0 < π * x := mul_pos Real.pi_pos hx
  refine div_le_div₀ ?_ (mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi h3.le (by linarith [Real.pi_pos]) h1) Real.pi_pos.le)
    (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [Real.pi_pos]))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1)
  exact mul_nonneg Real.pi_pos.le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)

/-! ### Bounds on intervals of steps -/

/-- An upper bound of the curvature on `[p, q]`, `q ≤ 128`, with `E` at least `e`. -/
def upperBound (p q : ℕ) (e : ℤ) : Option ℤ :=
  let s := if p ≤ 64 ∧ 64 ≤ q then (unit : ℤ) else max (sinValue p).2 (sinValue q).2
  if p = 0 then
    if 0 < e then some (-(-(s * unit) / e)) else none
  else
    let k := (cotValue p).2
    if 0 < e * k + s * unit then some (-(-(k * s * unit) / (e * k + s * unit))) else some k

/-- A lower bound of the curvature on `[p, q]`, `q ≤ 128`, with `E` at most `e`. -/
def lowerBound (p q : ℕ) (e : ℤ) : ℤ :=
  let s := max 0 (min (sinValue p).1 (sinValue q).1)
  let k := max 0 (cotValue q).1
  if q = 0 then 0
  else if 0 < e * k + s * unit then k * s * unit / (e * k + s * unit) else 0

/-- An upper bound of `c` times the curvature on `[p, q]`, `q ≤ 256`, with `E` between bounds. -/
def curvatureBound (c : ℤ) (p q : ℕ) (e : ℤ × ℤ) : Option ℤ :=
  if c = 0 then some 0
  else if q ≤ 128 then
    if 0 ≤ c then (upperBound p q e.1).map (c * ·) else some (c * lowerBound p q e.2)
  else if 128 ≤ p then
    if c ≤ 0 then (upperBound (256 - q) (256 - p) e.1).map (-c * ·)
    else some (-c * lowerBound (256 - q) (256 - p) e.2)
  else
    if 0 ≤ c then (upperBound p 128 e.1).map (c * ·)
    else (upperBound (256 - q) 128 e.1).map (-c * ·)

theorem cast_unit_pos : (0 : ℝ) < (unit : ℕ) := by
  simp [unit]

variable {p q : ℕ} {y : ℝ} {e : ℤ × ℤ}

theorem curvature_le_upperBound {B : ℤ} (hB : upperBound p q e.1 = some B) (hq : q ≤ 128)
    (he : Encloses e (heightTerm y)) (he0 : 0 ≤ e.1) (hx : 0 < x) (hpx : (p : ℝ) ≤ x * 256)
    (hxq : x * 256 ≤ q) : curvature x y * unit ≤ B := by
  have hq' : (q : ℝ) ≤ 128 := by exact_mod_cast hq
  have hx' : x ≤ 1 / 2 := by linarith
  have hpq : p ≤ q := by exact_mod_cast hpx.trans hxq
  have hU := cast_unit_pos
  set U : ℝ := ((unit : ℕ) : ℝ) with hUdef
  have he0' : (0 : ℝ) ≤ e.1 := by exact_mod_cast he0
  have hE : (e.1 : ℝ) / U ≤ heightTerm y := (div_le_iff₀ hU).2 he.1
  rw [curvature_eq_combine hx hx']
  set k := π * Real.cos (π * x) / Real.sin (π * x) with hk_def
  set σ := Real.sin (2 * π * x) with hσ_def
  have hk : 0 ≤ k := cot_term_nonneg hx hx'
  have hσ : 0 ≤ σ := sin_two_pi_mul_nonneg hx hx'
  set s : ℤ := if p ≤ 64 ∧ 64 ≤ q then (unit : ℤ) else max (sinValue p).2 (sinValue q).2
    with hs_def
  have hs : σ * U ≤ s := by
    rw [hs_def]
    split_ifs with h
    · simpa [hUdef] using mul_le_mul_of_nonneg_right (Real.sin_le_one (2 * π * x)) hU.le
    · rw [Int.cast_max]
      rcases not_and_or.1 h with h | h
      · refine le_trans ?_ (le_max_of_le_left (sinValue_mem (hpq.trans hq)).2)
        refine mul_le_mul_of_nonneg_right ?_ hU.le
        have : (65 : ℝ) ≤ p := by exact_mod_cast (by omega : 65 ≤ p)
        rw [hσ_def, ← Real.sin_pi_sub, ← Real.sin_pi_sub (π * p / 128)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      · refine le_trans ?_ (le_max_of_le_right (sinValue_mem hq).2)
        refine mul_le_mul_of_nonneg_right ?_ hU.le
        have : (q : ℝ) ≤ 63 := by exact_mod_cast (by omega : q ≤ 63)
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsU : σ ≤ (s : ℝ) / U := (le_div_iff₀ hU).2 hs
  have hs0 : (0 : ℝ) ≤ s := (mul_nonneg hσ hU.le).trans hs
  simp only [upperBound, ← hs_def] at hB
  by_cases hp : p = 0
  · simp only [hp, if_true] at hB
    split_ifs at hB with he1
    obtain rfl := Option.some_inj.1 hB
    have he1' : (0 : ℝ) < e.1 := by exact_mod_cast he1
    have hfl : ((-(s * unit) / e.1 : ℤ) : ℝ) * e.1 ≤ -((s : ℝ) * U) := by
      have := Int.ediv_mul_le (-(s * (unit : ℤ))) he1.ne'
      rw [hUdef]; exact_mod_cast this
    have h1 : combine k σ (heightTerm y) ≤ (s : ℝ) / e.1 := by
      refine (combine_le_div hk hσ ((div_pos he1' hU).trans_le hE)).trans ?_
      refine (div_le_div₀ (div_nonneg hs0 hU.le) hsU (div_pos he1' hU) hE).trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_right h1 hU.le).trans ?_
    rw [Int.cast_neg, div_mul_eq_mul_div, div_le_iff₀ he1']
    linarith
  · simp only [hp, if_false] at hB
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
    have hcot := (cotValue_mem (Nat.pos_of_ne_zero hp) (hpq.trans hq)).2
    have hkp : k ≤ π * Real.cos (π * p / 256) / Real.sin (π * p / 256) := by
      rw [hk_def, show π * (p : ℝ) / 256 = π * ((p : ℝ) / 256) by ring]
      exact cot_term_le (by positivity) (by linarith) hx'
    set K := (cotValue p).2
    split_ifs at hB with hpos
    · obtain rfl := Option.some_inj.1 hB
      have hpos' : (0 : ℝ) < (e.1 : ℝ) * K + s * U := by
        have := (Int.cast_pos (R := ℝ)).2 hpos
        push_cast at this
        exact this
      have hfl : ((-(K * s * unit) / (e.1 * K + s * unit) : ℤ) : ℝ) * (e.1 * K + s * U) ≤
          -((K : ℝ) * s * U) := by
        have := Int.ediv_mul_le (-(K * s * (unit : ℤ))) hpos.ne'
        rw [hUdef]; exact_mod_cast this
      have hden : (e.1 : ℝ) / U * (K / U) + s / U = ((e.1 : ℝ) * K + s * U) / (U * U) := by
        field_simp
      refine (mul_le_mul_of_nonneg_right (combine_le_combine (k' := (K : ℝ) / U) hk hσ
        (div_nonneg he0' hU.le) (hkp.trans ((le_div_iff₀ hU).2 hcot)) hsU hE
        (by rw [hden]; positivity)) hU.le).trans ?_
      rw [combine, hden, Int.cast_neg,
        show (K : ℝ) / U * (s / U) / (((e.1 : ℝ) * K + s * U) / (U * U)) * U =
          K * s * U / ((e.1 : ℝ) * K + s * U) by field_simp,
        div_le_iff₀ hpos']
      linarith
    · obtain rfl := Option.some_inj.1 hB
      exact (mul_le_mul_of_nonneg_right
        ((combine_le_left hk hσ (heightTerm_nonneg y)).trans hkp) hU.le).trans hcot

theorem lowerBound_le_curvature (hq : q ≤ 128) (he : Encloses e (heightTerm y)) (hx : 0 < x)
    (hpx : (p : ℝ) ≤ x * 256) (hxq : x * 256 ≤ q) :
    (lowerBound p q e.2 : ℝ) ≤ curvature x y * unit := by
  have hq' : (q : ℝ) ≤ 128 := by exact_mod_cast hq
  have hx' : x ≤ 1 / 2 := by linarith
  have hpq : p ≤ q := by exact_mod_cast hpx.trans hxq
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by linarith) hxq
    exact_mod_cast this
  have hU := cast_unit_pos
  set U : ℝ := ((unit : ℕ) : ℝ) with hUdef
  simp only [lowerBound, hq0.ne', if_false]
  split_ifs with hpos
  swap
  · simpa using mul_nonneg (curvature_nonneg_half hx hx' y) hU.le
  rw [curvature_eq_combine hx hx']
  set k := π * Real.cos (π * x) / Real.sin (π * x) with hk_def
  set σ := Real.sin (2 * π * x) with hσ_def
  have hk : 0 ≤ k := cot_term_nonneg hx hx'
  have hσ : 0 ≤ σ := sin_two_pi_mul_nonneg hx hx'
  set s := max 0 (min (sinValue p).1 (sinValue q).1) with hs_def
  set K := max 0 (cotValue q).1 with hK_def
  have hs : (s : ℝ) / U ≤ σ := by
    rw [div_le_iff₀ hU, hs_def, Int.cast_max, Int.cast_min, Int.cast_zero]
    refine max_le (mul_nonneg hσ hU.le) ?_
    have hmin : min (Real.sin (π * p / 128)) (Real.sin (π * q / 128)) ≤ σ := by
      have hp' : (p : ℝ) ≤ 128 := by exact_mod_cast hpq.trans hq
      exact strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmin hU.le)
    rw [min_mul_of_nonneg _ _ hU.le]
    exact min_le_min (sinValue_mem (hpq.trans hq)).1 (sinValue_mem hq).1
  have hK : (K : ℝ) / U ≤ k := by
    rw [div_le_iff₀ hU, hK_def, Int.cast_max, Int.cast_zero]
    refine max_le (mul_nonneg hk hU.le)
      ((cotValue_mem hq0 hq).1.trans (mul_le_mul_of_nonneg_right ?_ hU.le))
    rw [hk_def, show π * (q : ℝ) / 256 = π * ((q : ℝ) / 256) by ring]
    exact cot_term_le hx (by linarith) (by linarith)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) / U := div_nonneg (Int.cast_nonneg (le_max_left _ _)) hU.le
  have hK0 : (0 : ℝ) ≤ (K : ℝ) / U := div_nonneg (Int.cast_nonneg (le_max_left _ _)) hU.le
  have hpos' : (0 : ℝ) < (e.2 : ℝ) * K + s * U := by
    have := (Int.cast_pos (R := ℝ)).2 hpos
    push_cast at this
    exact this
  have hfl : ((K * s * unit / (e.2 * K + s * unit) : ℤ) : ℝ) * (e.2 * K + s * U) ≤
      (K : ℝ) * s * U := by
    have := Int.ediv_mul_le (K * s * (unit : ℤ)) hpos.ne'
    rw [hUdef]; exact_mod_cast this
  have hE : heightTerm y ≤ (e.2 : ℝ) / U := (le_div_iff₀ hU).2 he.2
  rcases (add_nonneg (mul_nonneg (heightTerm_nonneg y) hk) hσ).eq_or_lt with hz | hz
  · have hz2 := ((add_eq_zero_iff_of_nonneg
      (mul_nonneg (heightTerm_nonneg y) hk) hσ).1 hz.symm).2
    have : (s : ℝ) = 0 := by
      have := hs.trans hz2.le
      rw [div_le_iff₀ hU, zero_mul] at this
      exact le_antisymm this (Int.cast_nonneg (le_max_left _ _))
    rw [this, mul_zero, zero_mul] at hfl
    exact (nonpos_of_mul_nonpos_left hfl (by simpa [this] using hpos')).trans
      (mul_nonneg (combine_nonneg hk hσ (heightTerm_nonneg y)) hU.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (combine_le_combine hK0 hs0 (heightTerm_nonneg y) hK hs hE hz) hU.le)
    have hden : (e.2 : ℝ) / U * (K / U) + s / U = ((e.2 : ℝ) * K + s * U) / (U * U) := by
      field_simp
    rw [combine, hden, show (K : ℝ) / U * (s / U) / (((e.2 : ℝ) * K + s * U) / (U * U)) * U =
        K * s * U / ((e.2 : ℝ) * K + s * U) by field_simp, le_div_iff₀ hpos']
    exact hfl

/-- The bound holds. -/
theorem mul_curvature_le {c B : ℤ} (hB : curvatureBound c p q e = some B) (hq : q ≤ 256)
    (he : Encloses e (heightTerm y)) (he0 : 0 ≤ e.1) (hx : 0 < x) (hx1 : x < 1)
    (hpx : (p : ℝ) ≤ x * 256) (hxq : x * 256 ≤ q) : c * curvature x y * unit ≤ B := by
  have hU := cast_unit_pos
  set U : ℝ := ((unit : ℕ) : ℝ) with hUdef
  rw [mul_assoc]
  have hpq : p ≤ q := by exact_mod_cast hpx.trans hxq
  have hr : curvature x y = -curvature (1 - x) y := by
    rw [Canon.FiveTwo.curvature_one_sub, neg_neg]
  have h1 : ((256 - q : ℕ) : ℝ) ≤ (1 - x) * 256 := by rw [Nat.cast_sub hq]; push_cast; linarith
  have h2 : (1 - x) * 256 ≤ ((256 - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hpq.trans hq)]; push_cast; linarith
  have hup : ∀ {a b : ℕ} {z : ℝ} {V : ℤ} {d : ℤ}, upperBound a b e.1 = some V → b ≤ 128 →
      0 ≤ d → 0 < z → (a : ℝ) ≤ z * 256 → z * 256 ≤ b →
      (d : ℝ) * (curvature z y * U) ≤ ((d * V : ℤ) : ℝ) :=
    fun {a b z V d} hV hb hd hz ha hb' => by
      push_cast
      exact mul_le_mul_of_nonneg_left (curvature_le_upperBound hV hb he he0 hz ha hb')
        (Int.cast_nonneg hd)
  have hmid : ∀ {a : ℕ} {z : ℝ} {V d : ℤ}, upperBound a 128 e.1 = some V → a ≤ 128 → 0 ≤ d →
      0 < z → z ≤ 1 / 2 → -((d : ℝ) * (curvature z y * U)) ≤ ((d * V : ℤ) : ℝ) :=
    fun {a z V d} hV ha hd hz hz' => by
      have h := hup hV le_rfl hd (z := 1 / 2) (by norm_num)
        (by have := (Nat.cast_le (α := ℝ)).2 ha; push_cast at this; linarith) (by norm_num)
      have h0 : 0 ≤ (d : ℝ) * (curvature z y * U) :=
        mul_nonneg (Int.cast_nonneg hd) (mul_nonneg (curvature_nonneg_half hz hz' y) hU.le)
      have h0' : 0 ≤ (d : ℝ) * (curvature (1 / 2) y * U) :=
        mul_nonneg (Int.cast_nonneg hd)
          (mul_nonneg (curvature_nonneg_half (by norm_num) le_rfl y) hU.le)
      linarith
  rw [curvatureBound] at hB
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [if_pos rfl] at hB
    obtain rfl := Option.some_inj.1 hB
    simp
  rw [if_neg hc0] at hB
  by_cases hq' : q ≤ 128
  · rw [if_pos hq'] at hB
    split_ifs at hB with hc
    · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hB
      exact hup hV hq' hc hx hpx hxq
    · obtain rfl := Option.some_inj.1 hB
      push_cast
      exact mul_le_mul_of_nonpos_left (lowerBound_le_curvature hq' he hx hpx hxq)
        (Int.cast_nonpos.2 (le_of_not_ge hc))
  rw [if_neg hq'] at hB
  by_cases hp' : 128 ≤ p
  · rw [if_pos hp'] at hB
    split_ifs at hB with hc
    · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hB
      have := hup hV (by omega) (neg_nonneg.2 hc) (by linarith : 0 < 1 - x) h1 h2
      rw [hr]
      push_cast at this ⊢
      linarith
    · obtain rfl := Option.some_inj.1 hB
      have := mul_le_mul_of_nonneg_left (lowerBound_le_curvature (p := 256 - q) (q := 256 - p)
        (by omega) he (by linarith : 0 < 1 - x) h1 h2)
        (Int.cast_nonneg (R := ℝ) (le_of_not_ge hc))
      rw [hr]
      push_cast at this ⊢
      linarith
  rw [if_neg hp'] at hB
  split_ifs at hB with hc
  · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hB
    rcases le_total x (1 / 2) with hx2 | hx2
    · exact hup hV le_rfl hc hx hpx (by push_cast; linarith)
    · have := hmid hV (by omega) hc (by linarith : 0 < 1 - x) (by linarith)
      rw [hr]
      push_cast at this ⊢
      linarith
  · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hB
    have hc' : 0 ≤ -c := by omega
    rcases le_total x (1 / 2) with hx2 | hx2
    · have := hmid hV (by omega) hc' hx hx2
      push_cast at this ⊢
      linarith
    · have := hup hV le_rfl hc' (by linarith : 0 < 1 - x) h1 (by push_cast; linarith)
      rw [hr]
      push_cast at this ⊢
      linarith

/-! ### The height term -/

/-- The unit of heights. -/
def heightUnit : ℕ := 2 ^ 23

/-- The value of `cosh (2 u) - 1` from that of `cosh u - 1`. -/
def doubleCosh {α : Type*} [Add α] [Mul α] [Pow α ℕ] [OfNat α 2] [OfNat α 4] (C : α) : α :=
  2 * C ^ 2 + 4 * C

/-- Bounds of `E` in the unit of the tables, for `|y|` between `w₀` and `w₁` in units of
`2⁻²³`; none when `π |y| / 4` may exceed `1`. -/
def heightBounds (w₀ w₁ : ℕ) : Option (ℤ × ℤ) :=
  let a := piLower * w₀ / (4 * heightUnit)
  let b := piUpper * w₁ / (4 * heightUnit)
  if b ≤ 1 then
    some (max 0 ⌊doubleCosh (doubleCosh (doubleCosh (a ^ 2 / 2 + a ^ 4 / 24))) / piUpper * unit⌋,
      ⌈doubleCosh (doubleCosh (doubleCosh (b ^ 2 / 2 + b ^ 4 / 24 + b ^ 6 / 600))) /
        piLower * unit⌉)
  else none

theorem cosh_sub_one_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h ^ 2 / 2 + h ^ 4 / 24 ≤ Real.cosh h - 1 ∧
      Real.cosh h - 1 ≤ h ^ 2 / 2 + h ^ 4 / 24 + h ^ 6 / 600 := by
  constructor
  · have h2 := (Real.hasSum_cosh h).summable.sum_le_tsum (Finset.range 3)
      fun n _ => by rw [pow_mul]; positivity
    rw [(Real.hasSum_cosh h).tsum_eq] at h2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  · have h2 := Real.exp_bound (x := h) (by rwa [abs_of_nonneg h0]) (show 0 < 6 by norm_num)
    have h3 := Real.exp_bound (x := -h) (by rwa [abs_neg, abs_of_nonneg h0])
      (show 0 < 6 by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg h0] at h2 h3
    rw [Real.cosh_eq]
    have h6 : 0 ≤ h ^ 6 := pow_nonneg h0 6
    nlinarith [(abs_le.1 h2).2, (abs_le.1 h3).2]

theorem doubleCosh_cosh (u : ℝ) : doubleCosh (Real.cosh u - 1) = Real.cosh (2 * u) - 1 := by
  simp only [doubleCosh, Real.cosh_two_mul]
  have := Real.cosh_sq_sub_sinh_sq u
  linarith

theorem doubleCosh_le {C C' : ℝ} (h0 : 0 ≤ C) (h : C ≤ C') :
    0 ≤ doubleCosh C ∧ doubleCosh C ≤ doubleCosh C' := by
  simp only [doubleCosh]
  exact ⟨by positivity, by gcongr⟩

/-- The bounds of the height term hold. -/
theorem heightBounds_mem {w₀ w₁ : ℕ} {e : ℤ × ℤ} (he : heightBounds w₀ w₁ = some e) {y : ℝ}
    (h0 : (w₀ : ℝ) ≤ |y| * heightUnit) (h1 : |y| * heightUnit ≤ w₁) :
    Encloses e (heightTerm y) ∧ 0 ≤ e.1 := by
  simp only [heightBounds] at he
  split_ifs at he with hb
  obtain rfl := Option.some_inj.1 he
  refine ⟨?_, le_max_left _ _⟩
  obtain ⟨hl, hu⟩ := between_pi
  simp only at hl hu
  set h : ℝ := π * |y| / 4 with hh
  set a : ℚ := piLower * w₀ / (4 * heightUnit)
  set b : ℚ := piUpper * w₁ / (4 * heightUnit)
  have hH : (0 : ℝ) < (heightUnit : ℕ) := by simp [heightUnit]
  have hl0 : (0 : ℝ) < (piLower : ℝ) := by
    have : (0 : ℚ) < piLower := by norm_num [piLower]
    exact_mod_cast this
  have hu0 : (0 : ℝ) < (piUpper : ℝ) := Real.pi_pos.trans_le hu
  have ha : (a : ℝ) ≤ h := by
    simp only [a, hh]
    push_cast
    rw [div_le_div_iff₀ (by positivity) four_pos]
    nlinarith [mul_le_mul hl h0 (Nat.cast_nonneg _) Real.pi_pos.le]
  have hb' : h ≤ (b : ℝ) := by
    simp only [b, hh]
    push_cast
    rw [div_le_div_iff₀ four_pos (by positivity)]
    nlinarith [mul_le_mul hu h1 (by positivity) hu0.le]
  have ha0 : (0 : ℝ) ≤ a := by simp only [a]; push_cast; positivity
  have hh0 : 0 ≤ h := ha0.trans ha
  have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  obtain ⟨c1, c2⟩ := cosh_sub_one_bounds hh0 (hb'.trans hb1)
  have h8 : doubleCosh (doubleCosh (doubleCosh (Real.cosh h - 1))) =
      Real.cosh (2 * π * y) - 1 := by
    rw [doubleCosh_cosh, doubleCosh_cosh, doubleCosh_cosh, ← Real.cosh_abs (2 * π * y), abs_mul,
      abs_of_pos Real.two_pi_pos]
    congr 2
    rw [hh]
    ring
  have chain : ∀ {u u' : ℝ}, 0 ≤ u → u ≤ u' →
      doubleCosh (doubleCosh (doubleCosh u)) ≤ doubleCosh (doubleCosh (doubleCosh u')) :=
    fun h0 h => by
      obtain ⟨a1, b1⟩ := doubleCosh_le h0 h
      obtain ⟨a2, b2⟩ := doubleCosh_le a1 b1
      exact (doubleCosh_le a2 b2).2
  have hC : 0 ≤ Real.cosh (2 * π * y) - 1 := sub_nonneg.2 (Real.one_le_cosh _)
  have hlow := chain (u := (a : ℝ) ^ 2 / 2 + (a : ℝ) ^ 4 / 24) (by positivity)
    (le_trans (by gcongr) c1)
  have hhigh := chain (u' := (b : ℝ) ^ 2 / 2 + (b : ℝ) ^ 4 / 24 + (b : ℝ) ^ 6 / 600)
    (sub_nonneg.2 (Real.one_le_cosh h)) (c2.trans (by gcongr))
  rw [h8] at hlow hhigh
  simp only [doubleCosh] at hlow hhigh
  simp only [Encloses, heightTerm, Int.cast_max, Int.cast_zero, doubleCosh]
  constructor
  · refine max_le (by positivity) ?_
    have hf := (Rat.cast_le (K := ℝ)).2
      (Int.floor_le (doubleCosh (doubleCosh (doubleCosh (a ^ 2 / 2 + a ^ 4 / 24))) /
        piUpper * unit))
    simp only [doubleCosh] at hf
    push_cast at hf
    refine hf.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact (div_le_div_of_nonneg_right hlow hu0.le).trans
      (div_le_div_of_nonneg_left hC Real.pi_pos hu)
  · have hf := (Rat.cast_le (K := ℝ)).2
      (Int.le_ceil (doubleCosh (doubleCosh (doubleCosh
        (b ^ 2 / 2 + b ^ 4 / 24 + b ^ 6 / 600))) / piLower * unit))
    simp only [doubleCosh] at hf
    push_cast at hf
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hf
    exact (div_le_div_of_nonneg_left hC hl0 hl).trans (div_le_div_of_nonneg_right hhigh hl0.le)

end VolumeConjecture.Expansion.GridTable
