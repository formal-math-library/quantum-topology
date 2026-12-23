import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeCharts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.VertexSheet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The two sides of a sheet

With the shift that moves the port `i` to the height `i`, the low side of the drawing plane of a
sheet is lowered by it below a fixed height and the high side raised above one.

## Main definitions

* `Canon.Skein.portShift`: the shift.

## Main statements

* `Canon.Skein.sheetSpace_upperSide`, `Canon.Skein.sheetSpace_lowerSide`: the heights of the sides.
* `Canon.Skein.exists_directionFunction`: directions given at the ports extend to all places.
-/

noncomputable section

open Set Real Canon.GraphSplitting
open scoped ContDiff

namespace Canon.Skein

/-- The shift that moves the port `i` to the height `i`. -/
def portShift (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1), smoothTransition (4 * (x - k - 3 / 8))

/-- The shift is smooth. -/
lemma contDiff_portShift (n : ℕ) : ContDiff ℝ ∞ (portShift n) :=
  ContDiff.sum fun _ _ => smoothTransition.contDiff.comp (by fun_prop)

/-- The shift stays among the ports. -/
lemma portShift_mem (n : ℕ) (x : ℝ) : portShift n x ∈ Icc 0 ((n - 1 : ℕ) : ℝ) :=
  ⟨Finset.sum_nonneg fun _ _ => smoothTransition.nonneg _,
    (Finset.sum_le_sum fun _ _ => smoothTransition.le_one _).trans (by simp)⟩

/-- Near the port `i` the shift is `i`. -/
lemma portShift_eq {n i : ℕ} (hi : i < n) {x : ℝ} (h : |x - i| ≤ 1 / 8) : portShift n x = i := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [portShift, ← Finset.sum_range_add_sum_Ico _ (show i ≤ n - 1 by omega),
    Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun k hk => ?_, Finset.sum_eq_zero fun k hk => ?_]
  · simp
  · refine smoothTransition.zero_of_nonpos ?_
    have : (i : ℝ) ≤ k := Nat.cast_le.2 (Finset.mem_Ico.1 hk).1
    linarith
  · refine smoothTransition.one_of_one_le ?_
    have : (k : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hk
    linarith

variable {σ : ℝ → ℝ} {ε : ℤ → ℝ} {r₀ η B : ℝ} {n : ℕ} {z : StarCube.Space}

/-- A turn of less than a quarter keeps a point of the first quadrant away from the axis. -/
private lemma le_sin_mul_add_cos_mul {u Y m a : ℝ} (hm : 0 ≤ m) (hu : m ≤ u) (hY : m ≤ Y)
    (ha : a ∈ Icc 0 (π / 2)) : m ≤ sin a * u + cos a * Y := by
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, pi_pos])
  have hc : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [ha.1, pi_pos], ha.2⟩
  have h1 : 1 ≤ sin a + cos a := by
    nlinarith [sin_sq_add_cos_sq a, sin_le_one a, cos_le_one a]
  nlinarith [mul_le_mul_of_nonneg_left hu hs, mul_le_mul_of_nonneg_left hY hc]

/-- The second coordinate of a turned point that lies to the left and not far below. -/
private lemma le_rowTwist_snd {j : ℤ} {u Y : ℝ} (hu : -(1 / 8) ≤ u) (hu' : u ≤ -(1 / 14))
    (hY : -(1 / 5) ≤ Y) : 1 / 14 ≤ (rowTwist 1 (fun _ => -1) ((j : ℝ) + u, Y)).2 := by
  have hr : round ((j : ℝ) + u) = j :=
    round_eq_of_sq_lt (y := 0) (by rw [add_sub_cancel_left]; nlinarith)
  rcases le_or_gt Y (1 / 5) with hY' | hY'
  · rw [rowTwist_of_le (j := j) le_rfl (by simp only [add_sub_cancel_left]; nlinarith)]
    simp only [add_sub_cancel_left, neg_mul, one_mul, sin_neg, sin_pi_div_two, cos_neg,
      cos_pi_div_two]
    linarith
  · rw [rowTwist_of_round (p := ((j : ℝ) + u, Y)) (j := j) hr]
    simp only [discTwist, add_sub_cancel_left, neg_mul, one_mul, sin_neg, cos_neg]
    have h := le_sin_mul_add_cos_mul (u := -u) (Y := Y) (m := 1 / 14)
      (a := π / 2 * discCutoff (u ^ 2 + Y ^ 2)) (by norm_num) (by linarith) (by linarith)
      ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
        mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
    linarith

/-- The second coordinate of a turned point that lies to the right and not far above. -/
private lemma rowTwist_snd_le {j : ℤ} {u Y : ℝ} (hu : 1 / 14 ≤ u) (hu' : u ≤ 1 / 8)
    (hY : Y ≤ 1 / 5) : (rowTwist 1 (fun _ => -1) ((j : ℝ) + u, Y)).2 ≤ -(1 / 14) := by
  have h := le_rowTwist_snd (j := j) (u := -u) (Y := -Y) (by linarith) (by linarith) (by linarith)
  have hr : round ((j : ℝ) + u) = j :=
    round_eq_of_sq_lt (y := 0) (by rw [add_sub_cancel_left]; nlinarith)
  have hr' : round ((j : ℝ) + -u) = j :=
    round_eq_of_sq_lt (y := 0) (by rw [add_sub_cancel_left]; nlinarith)
  rw [rowTwist_of_round (p := ((j : ℝ) + -u, -Y)) (j := j) hr'] at h
  rw [rowTwist_of_round (p := ((j : ℝ) + u, Y)) (j := j) hr]
  simp only [discTwist, add_sub_cancel_left, neg_sq] at h ⊢
  linarith

/-- Far from the axis a point is not turned. -/
private lemma rowTwist_snd_of_ge {x Y : ℝ} (h : 1 / 2 ≤ |Y|) :
    (rowTwist 1 (fun _ => -1) (x, Y)).2 = Y := by
  rw [rowTwist_of_ge le_rfl]
  simp only
  nlinarith [sq_nonneg (x - round x), sq_abs Y]

/-- The low side of the sheet is lowered. -/
theorem sheetSpace_upperSide (hη : 0 < η) (hB : 1 ≤ B) (hz : z ∈ upperSide n) :
    sheetSpace σ (portShift n) ε r₀ η B z 2 ≤ -(η / 14) := by
  obtain ⟨-, hz⟩ := hz
  suffices h : 1 / 14 ≤ (rowTwist 1 (fun _ => -1) (z 0, z 1 - portShift n (z 0))).2 by
    rw [sheetSpace_two]
    have h' := (strictMono_of_deriv_pos (deriv_squashTo_pos (a := B) one_pos)).monotone h
    rw [squashTo_eq_self one_pos (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 14)]; linarith)]
      at h'
    nlinarith
  rcases hz with hz | ⟨i, hu, hu', hY⟩
  · obtain ⟨h0, h1⟩ := portShift_mem n (z 0)
    have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    rw [rowTwist_snd_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]
    linarith
  · rw [portShift_eq i.2 (abs_le.2 ⟨hu, by linarith⟩)]
    have e : z 0 = (((i : ℕ) : ℤ) : ℝ) + (z 0 - (i : ℕ)) := by push_cast; ring
    rw [e]
    exact le_rowTwist_snd hu hu' hY

/-- The high side of the sheet is raised. -/
theorem sheetSpace_lowerSide (hη : 0 < η) (hB : 1 ≤ B) (hz : z ∈ lowerSide n) :
    η / 14 ≤ sheetSpace σ (portShift n) ε r₀ η B z 2 := by
  obtain ⟨-, hz⟩ := hz
  suffices h : (rowTwist 1 (fun _ => -1) (z 0, z 1 - portShift n (z 0))).2 ≤ -(1 / 14) by
    rw [sheetSpace_two]
    have h' := (strictMono_of_deriv_pos (deriv_squashTo_pos (a := B) one_pos)).monotone h
    rw [squashTo_eq_self (x := -(1 / 14)) one_pos (by
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 14)]; linarith)] at h'
    nlinarith
  rcases hz with hz | ⟨i, hu, hu', hY⟩
  · obtain ⟨h0, -⟩ := portShift_mem n (z 0)
    rw [rowTwist_snd_of_ge (by rw [abs_of_nonpos (by linarith)]; linarith)]
    linarith
  · rw [portShift_eq i.2 (abs_le.2 ⟨by linarith, hu'⟩)]
    have e : z 0 = (((i : ℕ) : ℤ) : ℝ) + (z 0 - (i : ℕ)) := by push_cast; ring
    rw [e]
    exact rowTwist_snd_le hu hu' hY

/-- Increasing directions within a turn, given at the places `0, …, n - 1`, extend to all places
within one turn. -/
theorem exists_directionFunction {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (hmem : ∀ i, θ i ∈ Ico 0 (2 * π)) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, 0 < deriv σ x) ∧
      (∃ a, ∀ x, σ x ∈ Ioo a (a + 2 * π)) ∧ ∀ i : Fin n, σ (i : ℕ) = θ i := by
  have key : ∀ (τ : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ τ → (∀ x, 0 < deriv τ x) →
      ContDiff ℝ ∞ (fun x => a + π + 2 * arctan (τ x)) ∧
      (∀ x, 0 < deriv (fun x => a + π + 2 * arctan (τ x)) x) ∧
      ∀ x, a + π + 2 * arctan (τ x) ∈ Ioo a (a + 2 * π) := fun τ a hτ hτ' =>
    ⟨contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp hτ)), fun x => by
      rw [(((hτ.differentiable (by simp) x).hasDerivAt.arctan).const_mul 2 |>.const_add _).deriv]
      have := hτ' x
      positivity,
      fun x => ⟨by linarith [neg_pi_div_two_lt_arctan (τ x)],
        by linarith [arctan_lt_pi_div_two (τ x)]⟩⟩
  obtain _ | m := n
  · obtain ⟨h1, h2, h3⟩ := key id 0 contDiff_id (fun x => by simp)
    exact ⟨_, h1, h2, ⟨0, h3⟩, fun i => i.elim0⟩
  set a := (θ (Fin.last m) - 2 * π) / 2 with ha
  have hwin : ∀ i, (θ i - a - π) / 2 ∈ Ioo (-(π / 2)) (π / 2) := fun i => by
    have := (hmem i).1
    have := (hmem (Fin.last m)).2
    have := hθ.monotone (Fin.le_last i)
    constructor <;> linarith
  obtain ⟨τ, hτ, hτ', hτp⟩ := exists_increasing_through m (fun i => ((i : ℕ) : ℝ))
    (fun i => tan ((θ i - a - π) / 2)) (fun i j h => Nat.cast_lt.2 h)
    (fun i j h => strictMonoOn_tan (hwin i) (hwin j) (by linarith [hθ h]))
  obtain ⟨h1, h2, h3⟩ := key τ a hτ hτ'
  refine ⟨_, h1, h2, ⟨a, h3⟩, fun i => ?_⟩
  simp only [hτp, arctan_tan (hwin i).1 (hwin i).2]
  ring

end Canon.Skein

end
