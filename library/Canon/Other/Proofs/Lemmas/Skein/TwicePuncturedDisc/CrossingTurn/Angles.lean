import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceCriteria
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Squeeze
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A full turn at the crossing of a figure eight: coordinates

A narrow box around the crossing of the figure eight is turned about one of the two axes of the
disc, once around from one end of the box to the other. For the axis `across` the strands run
along the second axis, otherwise along the first one backwards; the strands are turned in the
plane of the remaining axis and the height scaled by `k`. The functions of this file depend on a
parameter only through the sine and cosine of its angle, so that the two strands are exchanged
by negating these.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.Skein.TwicePuncturedDisc.CrossingTurn

open Closure
open LineKink (oneTurn contDiff_oneTurn oneTurn_of_le oneTurn_of_ge)

variable (across : Bool) (k : ℝ)

/-- The direction in which the turned points move horizontally. -/
def axisVector : ℝ × ℝ := if across then (1, 0) else (0, 1)

/-- The coordinate in the moved direction of the figure eight at sine `S` and cosine `C`. -/
def offset (S C : ℝ) : ℝ := if across then 3 * S else 2 * S * C

/-- The coordinate along the strands of the figure eight. -/
def along (S C : ℝ) : ℝ := if across then 2 * S * C else -(3 * S)

/-- The coordinate along the strands of a point of the disc. -/
def alongOf (v : ℝ × ℝ) : ℝ := if across then v.2 else -v.1

/-- The coordinate in the moved direction of a point of the disc. -/
def offsetOf (v : ℝ × ℝ) : ℝ := if across then v.1 else v.2

/-- The sign of the crossing into which the turn carries the other one. -/
def crossingSign : ℝ := if across then 1 else -1

/-- The bump of the heights near the crossing. -/
def rise (S : ℝ) : ℝ := 1 - smoothTransition (10000 * S ^ 2)

/-- The cutoff of the box of the turn. -/
def boxCut (S : ℝ) : ℝ := 1 - smoothTransition ((10000 * S ^ 2 - 1) / 3)

/-- A step that is positive wherever the cosine may vanish. -/
def farStep (S : ℝ) : ℝ := smoothTransition ((S ^ 2 - 1 / 2500) / (1 / 4 - 1 / 2500))

/-- The excess height over one half of the figure eight with crossing of sign `c`. -/
def excess (c S C : ℝ) : ℝ := c * rise S * C / 50

/-- The angle of the turn at the coordinate `σ` along the strands. -/
def turnOf (σ : ℝ) : ℝ :=
  if across then oneTurn (arcsin σ * 1000 / (4 * π)) else oneTurn (arcsin (σ / 3) * 1000 / (2 * π))

/-- The cosine of the turn. -/
def turnCos (S C : ℝ) : ℝ := 1 + boxCut S * (cos (turnOf across (along across S C)) - 1)

/-- The sine of the turn. -/
def turnSin (S C : ℝ) : ℝ := boxCut S * sin (turnOf across (along across S C))

/-- Twice the angle of the raised crossing, seen along the strands. -/
def doubleAngle (S C : ℝ) : ℝ :=
  4 * arctan (crossingSign across * C * offset across S C /
    (√(C ^ 2 * (offset across S C ^ 2 + (k * excess (crossingSign across) S C) ^ 2) + farStep S) +
      crossingSign across * C * (k * excess (crossingSign across) S C)))

/-- The angle, at stage `u`, by which the raised crossing is turned. -/
def stageAngle (u S C : ℝ) : ℝ :=
  (1 - u) * boxCut S * (turnOf across (along across S C) - π - doubleAngle across k S C)

/-- The moved coordinate at stage `u`. -/
def stageOffset (u S C : ℝ) : ℝ :=
  offset across S C * cos (stageAngle across k u S C) +
    k * excess (crossingSign across) S C * sin (stageAngle across k u S C)

/-- The excess height at stage `u`, scaled by `k`. -/
def stageExcess (u S C : ℝ) : ℝ :=
  k * excess (crossingSign across) S C * cos (stageAngle across k u S C) -
    offset across S C * sin (stageAngle across k u S C)

/-! ### The cutoffs -/

lemma rise_mem (S : ℝ) : rise S ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

lemma rise_zero : rise 0 = 1 := by simp [rise, smoothTransition.zero]

lemma rise_eq_zero {S : ℝ} (h : 1 ≤ 10000 * S ^ 2) : rise S = 0 := by
  rw [rise, smoothTransition.one_of_one_le h, sub_self]

lemma boxCut_eq_one {S : ℝ} (h : 10000 * S ^ 2 ≤ 1) : boxCut S = 1 := by
  rw [boxCut, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma boxCut_eq_zero {S : ℝ} (h : 4 ≤ 10000 * S ^ 2) : boxCut S = 0 := by
  rw [boxCut, smoothTransition.one_of_one_le (by linarith), sub_self]

lemma farStep_nonneg (S : ℝ) : 0 ≤ farStep S := smoothTransition.nonneg _

lemma farStep_eq_zero {S : ℝ} (h : 10000 * S ^ 2 ≤ 4) : farStep S = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma farStep_pos {S : ℝ} (h : 1 / 2500 < S ^ 2) : 0 < farStep S :=
  smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))

lemma crossingSign_sq : crossingSign across ^ 2 = 1 := by cases across <;> simp [crossingSign]

lemma abs_crossingSign : |crossingSign across| = 1 := by cases across <;> simp [crossingSign]

/-- Near the crossing the cosine is close to `±1`. -/
lemma abs_cos_ge {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hS : S ^ 2 ≤ 1 / 4) : 4 / 5 ≤ |C| := by
  rw [← sqrt_sq_eq_abs]
  refine le_sqrt_of_sq_le ?_
  linarith

/-- Outside the rise the coordinate along the strands is beyond the turn, near the crossing. -/
lemma abs_along_ge {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hS : S ^ 2 ≤ 1 / 4) :
    |S| ≤ |along across S C| := by
  have := abs_cos_ge h hS
  cases across <;> simp only [along] <;> simp [abs_mul] <;> nlinarith [abs_nonneg S]

lemma abs_le_abs_arcsin {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ |arcsin x| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  nth_rw 1 [← sin_arcsin h1 h2]
  exact abs_sin_le_abs

/-- Beyond the hundredth along the strands the turn is whole. -/
lemma turnOf_whole {σ : ℝ} (h : 1 / 100 ≤ |σ|) :
    turnOf across σ = 0 ∧ σ < 0 ∨ turnOf across σ = 2 * π ∧ 0 < σ := by
  have hπ := pi_lt_d4
  have hσ : σ < 0 ∨ 0 < σ := by
    rcases lt_trichotomy σ 0 with h' | h' | h'
    · exact .inl h'
    · simp [h'] at h; norm_num at h
    · exact .inr h'
  have harc : ∀ c : ℝ, 0 < c → c ≤ 1 → c / 100 ≤ |arcsin (c * σ)| := fun c hc hc1 => by
    rcases le_or_gt |c * σ| 1 with h1 | h1
    · refine le_trans ?_ (abs_le_abs_arcsin h1)
      rw [abs_mul, abs_of_pos hc]
      nlinarith
    · have hp := pi_gt_three
      rcases lt_abs.1 h1 with h2 | h2
      · rw [arcsin_of_one_le h2.le, abs_of_pos (by positivity)]; linarith
      · rw [arcsin_of_le_neg_one (by linarith), abs_neg, abs_of_pos (by positivity)]; linarith
  rcases hσ with hσ | hσ
  · refine .inl ⟨?_, hσ⟩
    cases across <;> simp only [turnOf, Bool.false_eq_true, if_false, if_true] <;>
      refine oneTurn_of_le ?_ <;> rw [div_le_iff₀ (by positivity)]
    · have := harc (1 / 3) (by norm_num) (by norm_num)
      rw [one_div_mul_eq_div, abs_of_nonpos (arcsin_nonpos.2 (by linarith))] at this
      linarith
    · have := harc 1 one_pos le_rfl
      rw [one_mul, abs_of_nonpos (arcsin_nonpos.2 hσ.le)] at this
      linarith
  · refine .inr ⟨?_, hσ⟩
    cases across <;> simp only [turnOf, Bool.false_eq_true, if_false, if_true] <;>
      refine oneTurn_of_ge ?_ <;> rw [le_div_iff₀ (by positivity)]
    · have := harc (1 / 3) (by norm_num) (by norm_num)
      rw [one_div_mul_eq_div, abs_of_nonneg (arcsin_nonneg.2 (by linarith))] at this
      linarith
    · have := harc 1 one_pos le_rfl
      rw [one_mul, abs_of_nonneg (arcsin_nonneg.2 hσ.le)] at this
      linarith

/-! ### The double angle -/

/-- The double of twice the angle of a vector `(Z, X)` with `Z + D` positive. -/
lemma cos_sin_four_arctan {X Z D : ℝ} (hD : 0 < D) (hZ : 0 < D + Z)
    (h : X ^ 2 + Z ^ 2 = D ^ 2) :
    cos (4 * arctan (X / (D + Z))) * D ^ 2 = Z ^ 2 - X ^ 2 ∧
      sin (4 * arctan (X / (D + Z))) * D ^ 2 = 2 * X * Z := by
  set q := X / (D + Z) with hq
  have h1 : 1 + q ^ 2 = 2 * D / (D + Z) := by
    rw [hq]; field_simp; linear_combination h
  have h2 : 1 - q ^ 2 = 2 * Z / (D + Z) := by
    rw [hq]; field_simp; linear_combination -h
  have hc : cos (2 * arctan q) * D = Z := by
    rw [cos_two_mul, cos_sq_arctan]
    have h3 : (2 * (1 / (1 + q ^ 2)) - 1) * (1 + q ^ 2) = 1 - q ^ 2 := by field_simp; ring
    rw [h1, h2] at h3
    rw [h1]
    field_simp at h3 ⊢
    linarith
  have hs : sin (2 * arctan q) * D = X := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    have h4 : √(1 + q ^ 2) * √(1 + q ^ 2) = 1 + q ^ 2 := mul_self_sqrt (by positivity)
    rw [mul_assoc 2, div_mul_div_comm, mul_one, h4, h1, hq]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [show 4 * arctan q = 2 * (2 * arctan q) by ring, cos_two_mul']
    linear_combination (cos (2 * arctan q) * D + Z) * hc - (sin (2 * arctan q) * D + X) * hs
  · rw [show 4 * arctan q = 2 * (2 * arctan q) by ring, sin_two_mul]
    linear_combination (2 * cos (2 * arctan q) * D) * hs + 2 * X * hc

variable {across k}

lemma radicand_pos (hk : k ≠ 0) {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) :
    0 < C ^ 2 * (offset across S C ^ 2 + (k * excess (crossingSign across) S C) ^ 2) +
      farStep S := by
  rcases lt_or_ge (1 / 2500) (S ^ 2) with hS | hS
  · exact add_pos_of_nonneg_of_pos (by positivity) (farStep_pos hS)
  · have hC : C ≠ 0 := by rintro rfl; nlinarith
    refine add_pos_of_pos_of_nonneg (mul_pos (by positivity) ?_) (farStep_nonneg S)
    rcases eq_or_ne S 0 with rfl | hS0
    · refine add_pos_of_nonneg_of_pos (sq_nonneg _) ?_
      have := crossingSign_sq across
      rw [excess, rise_zero]
      have hc : crossingSign across ≠ 0 := by intro h0; rw [h0] at this; norm_num at this
      positivity
    · refine add_pos_of_pos_of_nonneg ?_ (sq_nonneg _)
      cases across <;> simp only [offset] <;> simp <;> positivity

lemma signed_excess_nonneg (hk : 0 ≤ k) (S C : ℝ) :
    0 ≤ crossingSign across * C * (k * excess (crossingSign across) S C) := by
  rw [excess, show crossingSign across * C * (k * (crossingSign across * rise S * C / 50)) =
    k * crossingSign across ^ 2 * rise S * C ^ 2 / 50 by ring, crossingSign_sq]
  have := (rise_mem S).1
  positivity

/-- Where the crossing is not raised, its double angle is a half turn to the side of the
coordinate along the strands. -/
lemma doubleAngle_of_flat {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1)
    (h1 : 1 ≤ 10000 * S ^ 2) (h2 : 10000 * S ^ 2 ≤ 4) :
    doubleAngle across k S C = if along across S C < 0 then -π else π := by
  have hr : excess (crossingSign across) S C = 0 := by simp [excess, rise_eq_zero h1]
  rw [doubleAngle, hr, farStep_eq_zero h2]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [← mul_pow, sqrt_sq_eq_abs]
  have hC := abs_cos_ge h (by linarith)
  have hne : C * offset across S C ≠ 0 := by
    have hS : S ≠ 0 := by rintro rfl; norm_num at h1
    have hC0 : C ≠ 0 := abs_pos.1 (by linarith)
    cases across <;> simp [offset, hS, hC0]
  have hsign : crossingSign across * C * offset across S C * (along across S C) ≥ 0 ∧
      along across S C ≠ 0 := by
    have hS : S ≠ 0 := by rintro rfl; norm_num at h1
    have hC0 : C ≠ 0 := abs_pos.1 (by linarith)
    cases across <;> simp [crossingSign, offset, along, hS, hC0] <;>
      nlinarith [sq_nonneg (S * C)]
  rw [mul_assoc]
  rcases abs_cases (crossingSign across * (C * offset across S C)) with ⟨ha, hp⟩ | ⟨ha, hp⟩
  all_goals
    have habs : |C * offset across S C| = |crossingSign across * (C * offset across S C)| := by
      rw [abs_mul (crossingSign across), abs_crossingSign, one_mul]
    rw [habs, ha]
  · rw [div_self (fun e => hne ((mul_eq_zero.1 e).resolve_left fun e0 => by
      simpa [e0] using crossingSign_sq across)), arctan_one, if_neg]
    · ring
    · rw [not_lt]
      by_contra hn
      have : 0 < crossingSign across * (C * offset across S C) := lt_of_le_of_ne hp fun e =>
        hne ((mul_eq_zero.1 e.symm).resolve_left fun e0 => by
          simpa [e0] using crossingSign_sq across)
      nlinarith [mul_neg_of_pos_of_neg this (not_le.1 hn), hsign.1]
  · rw [div_neg, div_self hp.ne, arctan_neg, arctan_one, if_pos]
    · ring
    · by_contra hn
      nlinarith [mul_neg_of_neg_of_pos hp (lt_of_le_of_ne (not_lt.1 hn) hsign.2.symm), hsign.1]

/-- Where the crossing is not raised the box of the turn adds nothing. -/
lemma stage_eq_zero_of_flat {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1)
    (h1 : 1 ≤ 10000 * S ^ 2) (h2 : 10000 * S ^ 2 ≤ 4) :
    turnOf across (along across S C) - π - doubleAngle across k S C = 0 ∧
      cos (turnOf across (along across S C)) = 1 ∧
      sin (turnOf across (along across S C)) = 0 := by
  have hσ : 1 / 100 ≤ |along across S C| := by
    refine le_trans ?_ (abs_along_ge across h (by linarith))
    rw [← sqrt_sq_eq_abs]
    exact le_sqrt_of_sq_le (by linarith)
  rw [doubleAngle_of_flat h h1 h2]
  rcases turnOf_whole across hσ with ⟨e, hs⟩ | ⟨e, hs⟩
  · rw [e, if_pos hs]; simp
  · rw [e, if_neg (not_lt.2 hs.le)]; simp; ring

/-- Inside the box the cutoff does not change the stage angle nor the turn. -/
lemma inside_box {u S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hS : 10000 * S ^ 2 ≤ 4) :
    stageAngle across k u S C =
        (1 - u) * (turnOf across (along across S C) - π - doubleAngle across k S C) ∧
      turnCos across S C = cos (turnOf across (along across S C)) ∧
      turnSin across S C = sin (turnOf across (along across S C)) := by
  rcases le_or_gt (10000 * S ^ 2) 1 with h1 | h1
  · simp [stageAngle, turnCos, turnSin, boxCut_eq_one h1]
  · obtain ⟨e1, e2, e3⟩ := stage_eq_zero_of_flat (across := across) (k := k) h h1.le hS
    simp [stageAngle, turnCos, turnSin, e1, e2, e3]

/-- Outside the box nothing moves. -/
lemma outside_box {u S C : ℝ} (hS : 4 ≤ 10000 * S ^ 2) :
    stageOffset across k u S C = offset across S C ∧ stageExcess across k u S C = 0 ∧
      excess (crossingSign across) S C = 0 ∧ turnCos across S C = 1 ∧ turnSin across S C = 0 := by
  have hr : excess (crossingSign across) S C = 0 := by
    simp [excess, rise_eq_zero (show 1 ≤ 10000 * S ^ 2 by linarith)]
  simp [stageOffset, stageExcess, stageAngle, turnCos, turnSin, boxCut_eq_zero hS, hr]

/-- At the first stage the points are those of the other crossing, turned. -/
lemma stage_zero (hk : 0 < k) {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) :
    stageOffset across k 0 S C = offset across S C * turnCos across S C +
        k * excess (-crossingSign across) S C * turnSin across S C ∧
      stageExcess across k 0 S C = k * excess (-crossingSign across) S C * turnCos across S C -
        offset across S C * turnSin across S C := by
  have hneg : excess (-crossingSign across) S C = -excess (crossingSign across) S C := by
    simp only [excess]; ring
  rcases le_or_gt (10000 * S ^ 2) 4 with hS | hS
  · obtain ⟨e1, e2, e3⟩ := inside_box (across := across) (k := k) (u := 0) h hS
    rw [stageOffset, stageExcess, e1, e2, e3, hneg, sub_zero, one_mul]
    set β := turnOf across (along across S C)
    set X := offset across S C with hX
    set Z := k * excess (crossingSign across) S C with hZ
    set φ := doubleAngle across k S C with hφ
    have hpos := radicand_pos (across := across) hk.ne' h
    rw [farStep_eq_zero hS, add_zero] at hpos
    set D := √(C ^ 2 * (X ^ 2 + Z ^ 2)) with hD
    have hDpos : 0 < D := sqrt_pos.2 hpos
    have hD2 : D ^ 2 = C ^ 2 * (X ^ 2 + Z ^ 2) := sq_sqrt hpos.le
    have hZ' := signed_excess_nonneg (across := across) hk.le S C
    obtain ⟨hc, hs⟩ := cos_sin_four_arctan (X := crossingSign across * C * X)
      (Z := crossingSign across * C * Z) hDpos (by linarith)
      (by rw [hD2]; linear_combination C ^ 2 * (X ^ 2 + Z ^ 2) * crossingSign_sq across)
    have hφ' : φ = 4 * arctan (crossingSign across * C * X /
        (D + crossingSign across * C * Z)) := by
      rw [hφ, doubleAngle, farStep_eq_zero hS, add_zero]
    rw [← hφ', hD2] at hc hs
    have hC : C ^ 2 ≠ 0 := fun e => by simp [e] at hpos
    have hc' : cos φ * (X ^ 2 + Z ^ 2) = Z ^ 2 - X ^ 2 := mul_left_cancel₀ hC (by
      linear_combination hc + C ^ 2 * (Z ^ 2 - X ^ 2) * crossingSign_sq across)
    have hs' : sin φ * (X ^ 2 + Z ^ 2) = 2 * X * Z := mul_left_cancel₀ hC (by
      linear_combination hs + C ^ 2 * (2 * X * Z) * crossingSign_sq across)
    have hXZ : 0 < X ^ 2 + Z ^ 2 := pos_of_mul_pos_right hpos (sq_nonneg _)
    have k1 : X * cos φ - Z * sin φ = -X := mul_right_cancel₀ hXZ.ne' (by
      linear_combination X * hc' - Z * hs')
    have k2 : Z * cos φ + X * sin φ = Z := mul_right_cancel₀ hXZ.ne' (by
      linear_combination Z * hc' + X * hs')
    rw [show β - π - φ = (β - φ) - π by ring, cos_sub_pi, sin_sub_pi, cos_sub, sin_sub]
    constructor
    · linear_combination (-cos β) * k1 + (-sin β) * k2
    · linear_combination (-cos β) * k2 + sin β * k1
  · obtain ⟨e1, e2, e3, e4, e5⟩ := outside_box (across := across) (k := k) (u := 0) (C := C) hS.le
    simp [e1, e2, e3, e4, e5, hneg]

variable (across k)

/-- At the last stage the points are those of the raised crossing. -/
lemma stage_one (S C : ℝ) : stageOffset across k 1 S C = offset across S C ∧
    stageExcess across k 1 S C = k * excess (crossingSign across) S C := by
  simp [stageOffset, stageExcess, stageAngle]

/-- The turn keeps the distance from the middle of the box. -/
lemma stage_sq (u S C : ℝ) : stageOffset across k u S C ^ 2 + stageExcess across k u S C ^ 2 =
    offset across S C ^ 2 + (k * excess (crossingSign across) S C) ^ 2 := by
  simp only [stageOffset, stageExcess]
  linear_combination (offset across S C ^ 2 + (k * excess (crossingSign across) S C) ^ 2) *
    sin_sq_add_cos_sq (stageAngle across k u S C)

/-- The other strand is the antipode in the plane of the turn. -/
lemma stage_antipode {u S C S' C' : ℝ} (hS : S' ^ 2 = S ^ 2) (hC : C' = -C)
    (hσ : along across S' C' = along across S C)
    (hX : offset across S' C' = -offset across S C) :
    stageOffset across k u S' C' = -stageOffset across k u S C ∧
      stageExcess across k u S' C' = -stageExcess across k u S C := by
  have hb : boxCut S' = boxCut S := by simp [boxCut, hS]
  have hr : excess (crossingSign across) S' C' = -excess (crossingSign across) S C := by
    simp only [excess, rise, hS, hC]; ring
  have hd : doubleAngle across k S' C' = doubleAngle across k S C := by
    rw [doubleAngle, doubleAngle, hr, hX, show farStep S' = farStep S by simp [farStep, hS], hC]
    ring_nf
  simp only [stageOffset, stageExcess, stageAngle, hb, hd, hσ, hX, hr]
  constructor <;> ring

end Canon.Skein.TwicePuncturedDisc.CrossingTurn

end
