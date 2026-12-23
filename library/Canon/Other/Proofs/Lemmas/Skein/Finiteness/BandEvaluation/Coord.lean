import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.Encircling.BoxPieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArc
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A box round the strands of a band

The strands of two diagrams on the two sides of a pillow cross a section of a slab on one half of
an ellipse, at places `rowPos` along its vertical axis. The coordinates `bandCoord` bend the middle
plane of a box onto that half ellipse near the places and leave the box as it is, up to scaling,
near the circle of radius three quarters; the vertical vector at a place goes to the unit vector
across the slab.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Skein

open LineKink (Space)

/-- The place, above the middle of the row, of a strand of a bundle of `n`, counted from the axis
of the slab. -/
def sidePos (n : ℕ) (i : Fin n) : ℝ :=
  √(1 - ((((i : ℝ) + 1) / (n + 1)) / 2) ^ 2) / 16

/-- The places of a row: `a` strands below, outwards from the axis, and `a'` above, inwards. -/
def rowPos (a a' : ℕ) : Fin (a + a') → ℝ :=
  Fin.append (fun i => -sidePos a i) fun j => sidePos a' j.rev

/-- The set of the places of a row. -/
def rowSet (a a' : ℕ) : Finset ℝ :=
  Finset.univ.image (rowPos a a')

/-- A bound, not attained, for the places of rows of at most `n` strands. -/
def rowBound (n : ℕ) : ℝ :=
  √(1 - (1 / ((n : ℝ) + 2) / 2) ^ 2) / 16

/-- The half ellipse over the vertical axis, cut off outside the rows of at most `n` strands. -/
def rowCurve (n : ℕ) (u : ℝ) : ℝ :=
  evenCutoff (rowBound n) ((rowBound n + 1 / 16) / 2) u * √(1 - 256 * u ^ 2) / 8

/-- What is added near the row: the half ellipse and a steep odd term. -/
def rowShift (c : ℝ) (n : ℕ) (u w : ℝ) : ℝ :=
  rowCurve n u + evenCutoff (1 / 16) (1 / 10) u * arctan (100 * (1 / (8 * c) - 1) * w) / 100

/-- The third coordinate of a box after bending: the identity from `7/10` on. -/
def bandHeight (c : ℝ) (n : ℕ) (u w : ℝ) : ℝ :=
  w + evenCutoff 0 (7 / 10) w * rowShift c n u w

/-- The coordinates of the bent box in a slab with ports of half width `width`. -/
def bandCoord (width c : ℝ) (n : ℕ) (p : Space) : Space :=
  !₂[3 / 4 + p 1 / 4, 8 * c / width * bandHeight c n (p 0) (p 2),
    c / (2 * width) + 8 * c / width * p 0]

variable {c : ℝ} {n : ℕ}

/-- The bound of the rows is below the semi-axis. -/
theorem rowBound_mem (n : ℕ) : 0 ≤ rowBound n ∧ rowBound n < 1 / 16 := by
  refine ⟨by unfold rowBound; positivity, ?_⟩
  rw [rowBound, div_lt_div_iff_of_pos_right (by norm_num), Real.sqrt_lt' one_pos]
  have : 0 < (1 / ((n : ℝ) + 2) / 2) ^ 2 := by positivity
  linarith

/-- The share of the thickness of a strand lies strictly between zero and one. -/
theorem share_mem {a : ℕ} (i : Fin a) :
    1 / ((a : ℝ) + 1) ≤ ((i : ℝ) + 1) / (a + 1) ∧ ((i : ℝ) + 1) / ((a : ℝ) + 1) < 1 := by
  have : (i : ℝ) + 1 ≤ a := by exact_mod_cast i.isLt
  exact ⟨by gcongr; simp, by rw [div_lt_one (by positivity)]; linarith⟩

/-- The places lie within the bound, off the middle. -/
theorem sidePos_mem {a : ℕ} (h : a ≤ n) (i : Fin a) :
    0 < sidePos a i ∧ sidePos a i < rowBound n := by
  obtain ⟨h₁, h₂⟩ := share_mem i
  have h₀ : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have hn : 1 / ((n : ℝ) + 2) < 1 / ((a : ℝ) + 1) := by
    have : (a : ℝ) ≤ n := by exact_mod_cast h
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor
  · refine div_pos (Real.sqrt_pos.2 ?_) (by norm_num)
    nlinarith
  · refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt ?_ ?_) (by norm_num) <;>
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    all_goals nlinarith

/-- Strands nearer the axis of the slab lie further from the middle of the row. -/
theorem sidePos_strictAnti (a : ℕ) : StrictAnti (sidePos a) := fun i j h => by
  obtain ⟨h₁, h₂⟩ := share_mem j
  have h' : ((i : ℝ) + 1) / ((a : ℝ) + 1) < ((j : ℝ) + 1) / ((a : ℝ) + 1) := by
    have : (i : ℝ) < j := by exact_mod_cast h
    gcongr
  have h₀ : (0 : ℝ) ≤ ((i : ℝ) + 1) / ((a : ℝ) + 1) := by positivity
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt ?_ ?_) (by norm_num) <;> nlinarith

/-- The places increase along the row. -/
theorem rowPos_strictMono (a a' : ℕ) : StrictMono (rowPos a a') := by
  intro i j h
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa [rowPos] using sidePos_strictAnti a (show i < j from h)
    | right j =>
      simp only [rowPos, Fin.append_left, Fin.append_right]
      linarith [(sidePos_mem le_rfl i).1, (sidePos_mem le_rfl j.rev).1]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [Fin.lt_def] at h; omega
    | right j => simpa [rowPos] using sidePos_strictAnti a' (Fin.rev_lt_rev.2 (by simpa using h))

/-- The places of a row lie strictly within its bound. -/
theorem abs_rowPos_lt {a a' : ℕ} (i : Fin (a + a')) : |rowPos a a' i| < rowBound (a + a') := by
  induction i using Fin.addCases with
  | left i =>
    simp only [rowPos, Fin.append_left, abs_neg]
    obtain ⟨h₁, h₂⟩ := sidePos_mem (Nat.le_add_right a a') i
    rwa [abs_of_pos h₁]
  | right i =>
    simp only [rowPos, Fin.append_right]
    obtain ⟨h₁, h₂⟩ := sidePos_mem (Nat.le_add_left a' a) i.rev
    rwa [abs_of_pos h₁]

/-- The cut off half ellipse is smooth. -/
theorem contDiff_rowCurve (n : ℕ) : ContDiff ℝ ∞ (rowCurve n) := by
  obtain ⟨h₀, h₁⟩ := rowBound_mem n
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge |u| (1 / 16) with hu | hu
  · refine (((contDiff_evenCutoff _ _).contDiffAt).mul ?_).div_const 8
    refine ContDiffAt.sqrt (by fun_prop) (ne_of_gt ?_)
    nlinarith [sq_abs u, abs_nonneg u]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show (rowBound n + 1 / 16) / 2 < |u| by linarith)] with y hy
    rw [rowCurve, evenCutoff_of_le_abs h₀ (by linarith) hy.le, zero_mul, zero_div]

/-- The cut off half ellipse is bounded by the semi-axis. -/
theorem abs_rowCurve_le (n : ℕ) (u : ℝ) : |rowCurve n u| ≤ 1 / 8 := by
  have h := evenCutoff_mem (rowBound n) ((rowBound n + 1 / 16) / 2) u
  have hs : √(1 - 256 * u ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  rw [rowCurve, abs_of_nonneg (div_nonneg (mul_nonneg h.1 (Real.sqrt_nonneg _)) (by norm_num))]
  exact div_le_div_of_nonneg_right (mul_le_one₀ h.2 (Real.sqrt_nonneg _) hs) (by norm_num)

/-- What is added near the row is small. -/
theorem abs_rowShift_le (c : ℝ) (n : ℕ) (u w : ℝ) : |rowShift c n u w| ≤ 1 / 8 + 2 / 125 := by
  refine (abs_add_le _ _).trans (add_le_add (abs_rowCurve_le n u) ?_)
  have h := evenCutoff_mem (1 / 16) (1 / 10) u
  have ha : |arctan (100 * (1 / (8 * c) - 1) * w)| ≤ 8 / 5 := abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (100 * (1 / (8 * c) - 1) * w), Real.pi_lt_d2],
      by linarith [Real.arctan_lt_pi_div_two (100 * (1 / (8 * c) - 1) * w), Real.pi_lt_d2]⟩
  rw [abs_div, abs_mul, abs_of_nonneg h.1, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
  nlinarith [mul_le_mul h.2 ha (abs_nonneg _) zero_le_one]

/-- Bending is smooth. -/
theorem contDiff_bandHeight (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bandHeight c n p.1 p.2 := by
  refine contDiff_snd.add (((contDiff_evenCutoff _ _).comp contDiff_snd).mul
    (((contDiff_rowCurve n).comp contDiff_fst).add
      ((((contDiff_evenCutoff _ _).comp contDiff_fst).mul ?_).div_const 100)))
  exact Real.contDiff_arctan.comp (contDiff_const.mul contDiff_snd)

/-- The slope of the cut-off in the height is small. -/
theorem abs_deriv_evenCutoff_le (w : ℝ) :
    |deriv (evenCutoff 0 (7 / 10)) w| ≤ 40 / 7 := by
  set y : ℝ := ((7 / 10) ^ 2 - w ^ 2) / ((7 / 10) ^ 2 - 0 ^ 2) with hy
  have hi : HasDerivAt (fun x : ℝ => ((7 / 10) ^ 2 - x ^ 2) / ((7 / 10) ^ 2 - 0 ^ 2))
      (-(2 * w) / ((7 / 10) ^ 2 - 0 ^ 2)) w := by
    simpa using ((hasDerivAt_pow 2 w).const_sub ((7 / 10 : ℝ) ^ 2)).div_const _
  have hs : HasDerivAt smoothTransition (deriv smoothTransition y) y :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  show |deriv (smoothTransition ∘ fun x : ℝ => _) w| ≤ _
  rw [(hs.comp w hi).deriv]
  rcases le_or_gt |w| (7 / 10) with hw | hw
  · have h₀ : 0 ≤ deriv smoothTransition y := smoothTransition.monotone.deriv_nonneg
    rw [abs_mul, abs_of_nonneg h₀, abs_div, abs_neg, abs_mul, abs_two]
    calc deriv smoothTransition y * (2 * |w| / |(7 / 10 : ℝ) ^ 2 - 0 ^ 2|)
        ≤ 2 * (2 * (7 / 10) / |(7 / 10 : ℝ) ^ 2 - 0 ^ 2|) := by
          gcongr
          exact deriv_smoothTransition_le_two y
      _ = 40 / 7 := by norm_num
  · have : y ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
      nlinarith [sq_abs w, abs_nonneg w]
    rw [deriv_smoothTransition_eq_zero (.inl this), zero_mul]
    norm_num

/-- The derivative of bending in the height. -/
theorem hasDerivAt_bandHeight (c : ℝ) (n : ℕ) (u w : ℝ) :
    HasDerivAt (bandHeight c n u) (1 + (deriv (evenCutoff 0 (7 / 10)) w * rowShift c n u w +
      evenCutoff 0 (7 / 10) w * (evenCutoff (1 / 16) (1 / 10) u *
        (1 / (1 + (100 * (1 / (8 * c) - 1) * w) ^ 2) * (100 * (1 / (8 * c) - 1))) / 100))) w := by
  have hB : HasDerivAt (evenCutoff 0 (7 / 10)) (deriv (evenCutoff 0 (7 / 10)) w) w :=
    ((contDiff_evenCutoff _ _).differentiable (by simp) _).hasDerivAt
  have hA : HasDerivAt (fun x => arctan (100 * (1 / (8 * c) - 1) * x))
      (1 / (1 + (100 * (1 / (8 * c) - 1) * w) ^ 2) * (100 * (1 / (8 * c) - 1))) w :=
    (Real.hasDerivAt_arctan _).comp w (by simpa using (hasDerivAt_id w).const_mul _)
  exact (hasDerivAt_id w).add (hB.mul (((hA.const_mul _).div_const 100).const_add _))

/-- Bending increases with the height. -/
theorem deriv_bandHeight_pos (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) (u w : ℝ) :
    0 < deriv (bandHeight c n u) w := by
  rw [(hasDerivAt_bandHeight c n u w).deriv]
  have h₁ : |deriv (evenCutoff 0 (7 / 10)) w * rowShift c n u w| ≤ 40 / 7 * (1 / 8 + 2 / 125) := by
    rw [abs_mul]
    exact mul_le_mul (abs_deriv_evenCutoff_le w) (abs_rowShift_le c n u w) (abs_nonneg _)
      (by norm_num)
  have h₂ : 0 ≤ 1 / (8 * c) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  have h₃ := evenCutoff_mem 0 (7 / 10) w
  have h₄ := evenCutoff_mem (1 / 16) (1 / 10) u
  have h₅ : 0 ≤ evenCutoff 0 (7 / 10) w * (evenCutoff (1 / 16) (1 / 10) u *
      (1 / (1 + (100 * (1 / (8 * c) - 1) * w) ^ 2) * (100 * (1 / (8 * c) - 1))) / 100) := by
    refine mul_nonneg h₃.1 (div_nonneg (mul_nonneg h₄.1 (mul_nonneg ?_ ?_)) (by norm_num)) <;>
      positivity
  linarith [abs_le.1 h₁]

/-- Bending is increasing in the height. -/
theorem bandHeight_strictMono (hc : 0 < c) (hc8 : c ≤ 1 / 8) (n : ℕ) (u : ℝ) :
    StrictMono (bandHeight c n u) :=
  strictMono_of_deriv_pos (deriv_bandHeight_pos hc hc8 n u)

/-- Bending is the identity far from the middle plane and from the vertical axis. -/
theorem bandHeight_of_far (c : ℝ) (n : ℕ) {u w : ℝ} (h : 1 / 10 ≤ |u| ∨ 7 / 10 ≤ |w|) :
    bandHeight c n u w = w := by
  obtain ⟨h₀, h₁⟩ := rowBound_mem n
  rcases h with h | h
  · rw [bandHeight, rowShift, rowCurve, evenCutoff_of_le_abs h₀ (by linarith) (by linarith),
      evenCutoff_of_le_abs (by norm_num) (by norm_num) h]
    ring
  · rw [bandHeight, evenCutoff_of_le_abs le_rfl (by norm_num) h]
    ring

/-- In the middle plane bending gives the half ellipse. -/
theorem bandHeight_zero (c : ℝ) {u : ℝ} (hu : |u| ≤ rowBound n) :
    bandHeight c n u 0 = √(1 - 256 * u ^ 2) / 8 := by
  obtain ⟨h₀, h₁⟩ := rowBound_mem n
  rw [bandHeight, rowShift, rowCurve, evenCutoff_of_abs_le h₀ (by linarith) hu,
    evenCutoff_of_abs_le le_rfl (by norm_num) (le_of_eq abs_zero)]
  simp

/-- Near the vertical axis the middle plane is stretched to the unit across the slab. -/
theorem deriv_bandHeight_zero (c : ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 16) :
    deriv (bandHeight c n u) 0 = 1 / (8 * c) := by
  have hd : deriv (evenCutoff 0 (7 / 10)) 0 = 0 := by
    have hi : HasDerivAt (fun x : ℝ => ((7 / 10) ^ 2 - x ^ 2) / ((7 / 10) ^ 2 - 0 ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub ((7 / 10 : ℝ) ^ 2)).div_const _
    show deriv (smoothTransition ∘ fun x : ℝ => _) 0 = 0
    rw [(((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp 0
      hi).deriv, mul_zero]
  rw [(hasDerivAt_bandHeight c n u 0).deriv, hd,
    evenCutoff_of_abs_le (by norm_num) (by norm_num) hu,
    evenCutoff_of_abs_le le_rfl (by norm_num) (le_of_eq abs_zero)]
  simp

/-- The bent coordinates are smooth. -/
theorem contDiff_bandCoord (width c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (bandCoord width c n) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add ((h 1).div_const 4)
  · exact contDiff_const.mul ((contDiff_bandHeight c n).comp ((h 0).prodMk (h 2)))
  · exact contDiff_const.add (contDiff_const.mul (h 0))

/-- The derivative of the bent coordinates, through that of the bending. -/
theorem fderiv_bandCoord (width c : ℝ) (n : ℕ) (q v : Space) :
    fderiv ℝ (bandCoord width c n) q v = !₂[v 1 / 4, 8 * c / width *
      fderiv ℝ (fun p : Space => bandHeight c n (p 0) (p 2)) q v, 8 * c / width * v 0] := by
  have hd := (contDiff_bandCoord width c n).differentiable (by simp) q
  have hp : ∀ i : Fin 3, HasFDerivAt (fun p : Space => p i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have hh : HasFDerivAt (fun p : Space => bandHeight c n (p 0) (p 2))
      (fderiv ℝ (fun p : Space => bandHeight c n (p 0) (p 2)) q) q :=
    (((contDiff_bandHeight c n).differentiable (by simp) _).comp q
      ((hp 0).prodMk (hp 2)).differentiableAt).hasFDerivAt
  have hi : ∀ (i : Fin 3) (L : Space →L[ℝ] ℝ),
      HasFDerivAt (fun p => bandCoord width c n p i) L q →
      (fderiv ℝ (bandCoord width c n) q v) i = L v := fun i L h =>
    congrArg (· v) (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q
      hd.hasFDerivAt).unique h)
  have h₀ := hi 0 _ ((((hp 1).mul_const (4 : ℝ)⁻¹).const_add (3 / 4)).congr_of_eventuallyEq
    (.of_eq (funext fun p => by simp [bandCoord, div_eq_mul_inv])))
  have h₁ := hi 1 _ ((hh.const_mul (8 * c / width)).congr_of_eventuallyEq
    (.of_eq (funext fun p => by simp [bandCoord])))
  have h₂ := hi 2 _ ((((hp 0).const_mul (8 * c / width)).const_add
    (c / (2 * width))).congr_of_eventuallyEq
    (.of_eq (funext fun p => by simp [bandCoord])))
  ext i
  fin_cases i
  · simpa [div_eq_mul_inv, mul_comm] using h₀
  · simpa using h₁
  · simpa using h₂

/-- The derivative of bending along the vertical is its slope. -/
theorem fderiv_bandHeight_vertical (c : ℝ) (n : ℕ) (q : Space) :
    fderiv ℝ (fun p : Space => bandHeight c n (p 0) (p 2)) q vertical =
      deriv (bandHeight c n (q 0)) (q 2) := by
  have hh : DifferentiableAt ℝ (fun p : Space => bandHeight c n (p 0) (p 2)) q :=
    ((contDiff_bandHeight c n).differentiable (by simp) _).comp q
      (((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiableAt).prodMk
        (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).differentiableAt)
  have h : HasLineDerivAt ℝ (fun p : Space => bandHeight c n (p 0) (p 2))
      (deriv (bandHeight c n (q 0)) (q 2)) q vertical := by
    have hd := (hasDerivAt_bandHeight c n (q 0) (q 2)).differentiableAt.hasDerivAt
    rw [← add_zero (q 2)] at hd
    have := hd.comp_const_add (q 2) 0
    simpa [HasLineDerivAt, vertical] using this
  exact (hh.hasFDerivAt.hasLineDerivAt vertical).unique h

/-- The bent coordinates carry the cube onto a box. -/
theorem bandCoord_image_modelBox {width : ℝ} (hw : 0 < width) (hc : 0 < c) (hc8 : c ≤ 1 / 8)
    (n : ℕ) :
    bandCoord width c n '' modelBox = {q | |q 0 - 3 / 4| < 1 / 4 ∧ |q 1| < 8 * c / width ∧
      |q 2 - c / (2 * width)| < 8 * c / width} := by
  have hs : 0 < 8 * c / width := by positivity
  have hmono := fun u => bandHeight_strictMono hc hc8 n u
  have h1 : ∀ u, bandHeight c n u 1 = 1 ∧ bandHeight c n u (-1) = -1 := fun u =>
    ⟨bandHeight_of_far c n (.inr (by norm_num)), bandHeight_of_far c n (.inr (by norm_num))⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hl, hu⟩ := abs_lt.1 (hp 2)
    refine ⟨?_, ?_, ?_⟩ <;> simp [bandCoord]
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hp 1]
    · rw [abs_of_pos hs]
      refine mul_lt_of_lt_one_right hs (abs_lt.2 ⟨?_, ?_⟩)
      · rw [← (h1 (p 0)).2]; exact hmono _ hl
      · rw [← (h1 (p 0)).1]; exact hmono _ hu
    · rw [abs_of_pos hs]
      exact mul_lt_of_lt_one_right hs (hp 0)
  · rintro ⟨h₀, h₁', h₂⟩
    set u := (q 2 - c / (2 * width)) / (8 * c / width) with hu
    set y := q 1 / (8 * c / width) with hy
    have hy1 : |y| < 1 := by rw [hy, abs_div, abs_of_pos hs, div_lt_one hs]; exact h₁'
    have hcont : Continuous (bandHeight c n u) :=
      (contDiff_bandHeight c n).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨w, hw', hwy⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn
      (show y ∈ Ioo (bandHeight c n u (-1)) (bandHeight c n u 1) by
        rw [(h1 u).1, (h1 u).2]; exact abs_lt.1 hy1)
    refine ⟨!₂[u, 4 * (q 0 - 3 / 4), w], fun i => ?_, ?_⟩
    · fin_cases i
      · show |u| < 1
        rw [hu, abs_div, abs_of_pos hs, div_lt_one hs]
        exact h₂
      · show |4 * (q 0 - 3 / 4)| < 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · exact abs_lt.2 hw'
    · ext i
      fin_cases i
      · simp [bandCoord]
      · simp [bandCoord, hwy, hy]; field_simp
      · simp [bandCoord, hu]; field_simp; ring

end Canon.Skein
