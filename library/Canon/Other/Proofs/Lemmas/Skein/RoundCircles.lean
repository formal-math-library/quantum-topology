import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneLoops
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Convex.Contractible

/-!
# Round circles over the half plane and the point they enclose

Horizontal round circles with centres on one axis form vertically framed links. Moved into the
half plane by the exponential chart, a circle encloses its inner points in every chart: if an
embedded plane carries the standard circle onto it, then the square around that circle covers
those points.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein.Closure

/-- The circles at height `z` of radii `R i` with centres `(c i, 0)`, which are pairwise
disjoint. -/
def roundCircles {n : ℕ} (z : ℝ) (c R : Fin n → ℝ) (hR : ∀ i, 0 < R i)
    (h : ∀ i j x y, (x - c i) ^ 2 + y ^ 2 = R i ^ 2 → (x - c j) ^ 2 + y ^ 2 = R j ^ 2 → i = j) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := n
  band i := vband (fun t => c i + R i * (cn t - sn t)) (fun t => c i + R i * (cn t + sn t)) fun _ =>
      z
  isFramedLinkBand := by
    refine isFramedLinkBand_vband
      (fun i => contDiff_const.add (contDiff_const.mul (contDiff_cn.sub contDiff_sn)))
      (fun i => contDiff_const.add (contDiff_const.mul (contDiff_cn.add contDiff_sn)))
      (fun _ => contDiff_const) (fun i t => by simp [sn_add_one, cn_add_one])
      (fun i j s t hu hw _ => ?_) fun i t => ?_
    · have ec : c i + R i * cn s = c j + R j * cn t := by linarith
      have es : R i * sn s = R j * sn t := by linarith
      obtain rfl : i = j := h i j (c i + R i * cn s) (R i * sn s)
        (by linear_combination R i ^ 2 * sn_sq_add_cn_sq s)
        (by rw [ec, es]; linear_combination R j ^ 2 * sn_sq_add_cn_sq t)
      exact ⟨rfl, exists_eq_add_int (mul_left_cancel₀ (hR i).ne' es)
        (mul_left_cancel₀ (hR i).ne' (add_left_cancel ec))⟩
    · have du : HasDerivAt (fun t => c i + R i * (cn t - sn t)) _ t :=
        (((hasDerivAt_cn t).sub (hasDerivAt_sn t)).const_mul (R i)).const_add (c i)
      have dw : HasDerivAt (fun t => c i + R i * (cn t + sn t)) _ t :=
        (((hasDerivAt_cn t).add (hasDerivAt_sn t)).const_mul (R i)).const_add (c i)
      rw [du.deriv, dw.deriv]
      by_contra hne
      push Not at hne
      have hpos : R i * π ≠ 0 := mul_ne_zero (hR i).ne' pi_ne_zero
      have h1 : R i * π * sn t = 0 := by linarith [hne.1, hne.2]
      have h2 : R i * π * cn t = 0 := by linarith [hne.1, hne.2]
      have := sn_sq_add_cn_sq t
      rw [(mul_eq_zero.1 h1).resolve_left hpos, (mul_eq_zero.1 h2).resolve_left hpos] at this
      norm_num at this

variable {n : ℕ} {z : ℝ} {c R : Fin n → ℝ} {hR : ∀ i, 0 < R i}
  {h : ∀ i j x y, (x - c i) ^ 2 + y ^ 2 = R i ^ 2 → (x - c j) ^ 2 + y ^ 2 = R j ^ 2 → i = j}

lemma isVertical_roundCircles : IsVertical (roundCircles z c R hR h) := fun _ _ => rfl

lemma abs_height_roundCircles (hz : |z| < 1) :
    ∀ i t, |((roundCircles z c R hR h).band i t).proj 2| < 1 :=
  fun _ _ => by simpa [roundCircles, vband, lift] using hz

lemma mem_roundCircles_image {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ (roundCircles z c R hR h).image ↔
      ∃ i, (p 0 - c i) ^ 2 + p 1 ^ 2 = R i ^ 2 ∧ p 2 = z := by
  simp only [FramedLink.mem_image, roundCircles, vband, lift]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, ?_, by simp⟩
    simp only [pt_zero, pt_one]
    linear_combination R i ^ 2 * sn_sq_add_cn_sq t
  · rintro ⟨i, hi, h2⟩
    have hne := (hR i).ne'
    obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := p 1 / R i) (C := (p 0 - c i) / R i) (by
      field_simp
      linarith)
    refine ⟨i, t, ?_⟩
    rw [exists_pt p, pt_eq_iff, hs, hc, h2]
    refine ⟨?_, ?_, rfl⟩
    · field_simp
      ring
    · field_simp
      ring

/-- The circles of radii `1/2` and `4` about the origin. -/
def nestedCircles : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  roundCircles 0 ![0, 0] ![1 / 2, 4] (fun i => by fin_cases i <;> norm_num) fun i j x y hi hj => by
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at hi hj; linarith)

/-- The circles of radius `1/2` about `(0, 0)` and `(3, 0)`. -/
def besideCircles : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  roundCircles 0 ![0, 3] (fun _ => 1 / 2) (fun _ => by norm_num) fun i j x y hi hj => by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (norm_num at hi hj
           nlinarith [sq_nonneg (x - 3 / 2), sq_nonneg y])

/-- The circle of radius `1/2` about `(3, 0)`. -/
def sideCircle : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  roundCircles 0 (fun _ : Fin 1 => 3) (fun _ => 1 / 2) (fun _ => by norm_num)
    fun i j _ _ _ _ => Subsingleton.elim i j

lemma isVertical_nestedCircles : IsVertical nestedCircles := isVertical_roundCircles

lemma abs_height_nestedCircles : ∀ i t, |(nestedCircles.band i t).proj 2| < 1 :=
  abs_height_roundCircles (by simp)

lemma isVertical_besideCircles : IsVertical besideCircles := isVertical_roundCircles

lemma abs_height_besideCircles : ∀ i t, |(besideCircles.band i t).proj 2| < 1 :=
  abs_height_roundCircles (by simp)

lemma isVertical_sideCircle : IsVertical sideCircle := isVertical_roundCircles

lemma abs_height_sideCircle : ∀ i t, |(sideCircle.band i t).proj 2| < 1 :=
  abs_height_roundCircles (by simp)

/-- A circle of radius `1/2` at height `1/2` through the point `(a, 0)`. -/
def overCircle (a : ℝ) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  roundCircles (1 / 2) (fun _ : Fin 1 => a + 1 / 2) (fun _ => 1 / 2) (fun _ => by norm_num)
    fun i j _ _ _ _ => Subsingleton.elim i j

lemma isVertical_overCircle (a : ℝ) : IsVertical (overCircle a) := isVertical_roundCircles

lemma abs_height_overCircle (a : ℝ) : ∀ i t, |((overCircle a).band i t).proj 2| < 1 :=
  abs_height_roundCircles (by norm_num [abs_lt])

lemma mem_overCircle (a : ℝ) : (!₂[a, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ (overCircle a).image
    :=
  mem_roundCircles_image.2 ⟨0, by norm_num, rfl⟩

/-- No continuous periodic argument follows a curve that passes through the upper half plane from
the positive to the negative axis and back through the lower half plane. -/
lemma false_of_periodic_argument {a : ℝ → ℝ} (ha : Continuous a) (hp : a (2 * π) = a 0)
    (h0 : sin (a 0) = 0) (h0' : 0 < cos (a 0)) (h1 : sin (a π) = 0) (h1' : cos (a π) < 0)
    (up : ∀ s ∈ Ioo 0 π, 0 < sin (a s)) (down : ∀ s ∈ Ioo π (2 * π), sin (a s) < 0) : False := by
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h0
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h1
  have hne : a π ≠ a 0 := fun e => by rw [e] at h1'; linarith
  have hmk : m ≠ k := fun e => hne (by rw [← hm, ← hk, e])
  rcases hmk.lt_or_gt with hlt | hlt
  · have hge : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hgap : a 0 + π ≤ a π := by
      rw [← hm, ← hk]
      nlinarith [pi_pos]
    obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' (by linarith [pi_pos]) ha.continuousOn
      (show a 0 + π / 2 ∈ Ioo (a (2 * π)) (a π) by
        rw [hp]; constructor <;> linarith [pi_pos])
    have := down s hs
    rw [e, sin_add_pi_div_two] at this
    linarith
  · have hge : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hgap : a π + π ≤ a 0 := by
      rw [← hm, ← hk]
      nlinarith [pi_pos]
    obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' pi_pos.le ha.continuousOn
      (show a 0 - π / 2 ∈ Ioo (a π) (a 0) by constructor <;> linarith [pi_pos])
    have := up s hs
    rw [e, sin_sub_pi_div_two] at this
    linarith

/-- An embedded plane that carries the standard circle onto the circle of radius `4` covers the
point at distance `1/2` inside by the square around the standard circle. -/
lemma exists_mem_square_of_encircling {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2}
    (hψ : Topology.IsEmbedding ψ)
    (h : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 ^ 2 + q 1 ^ 2 = 16 →
      ∃ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 = 1 / 4 ∧ ψ v = expChart q) :
    ∃ v : EuclideanSpace ℝ (Fin 2), (∀ i, |v i| < 1) ∧ ψ v = expChart !₂[1 / 2, 0] := by
  by_contra hno
  push Not at hno
  let clampSquare : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => !₂[max (-(1 / 2)) (min (v 0) (1 / 2)), max (-(1 / 2)) (min (v 1) (1 / 2))]
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun v =>
    ((((ψ (clampSquare v)).1 0 - exp (1 / 2) : ℝ) : ℂ)) +
      (((ψ (clampSquare v)).1 1 : ℝ) : ℂ) * Complex.I
  have hg : Continuous g := by
    have hc : Continuous clampSquare :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    have := continuous_subtype_val.comp (hψ.continuous.comp hc)
    fun_prop
  have hg0 : ∀ v, g v ≠ 0 := by
    intro v hv
    have hr := congrArg Complex.re hv
    have hi := congrArg Complex.im hv
    simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hr hi
    ring_nf at hr hi
    refine hno (clampSquare v) (fun i => ?_) (Subtype.ext ?_)
    · have h1 : ∀ x : ℝ, |max (-(1 / 2)) (min x (1 / 2))| < 1 := fun x => abs_lt.2
        ⟨by linarith [le_max_left (-(1 / 2 : ℝ)) (min x (1 / 2))],
          max_lt (by norm_num) (min_lt_of_right_lt (by norm_num))⟩
      fin_cases i <;> simpa [clampSquare] using h1 _
    · rw [val_expChart]
      have e0 : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
      have e1 : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      rw [e0, e1]
      ext i
      fin_cases i
      · show (ψ (clampSquare v)).1 0 = exp (1 / 2)
        linarith
      · show (ψ (clampSquare v)).1 1 = 0
        linarith
  obtain ⟨θ, hθ, hexp⟩ := exists_continuous_log hg hg0
  choose w hw hψw using fun s : ℝ =>
    h !₂[4 * cos s, 4 * sin s] (by simp; linear_combination 16 * sin_sq_add_cos_sq s)
  have hwc : Continuous w := by
    rw [hψ.isInducing.continuous_iff, show ψ ∘ w = _ from funext hψw]
    exact isOpenEmbedding_expChart.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  have hwp : w (2 * π) = w 0 := hψ.injective (by rw [hψw, hψw]; simp)
  have val : ∀ s, Complex.exp (θ (w s)) =
      ((exp (4 * cos s) - exp (1 / 2) : ℝ) : ℂ) + ((4 * sin s : ℝ) : ℂ) * Complex.I := by
    intro s
    have hb : ∀ i, |w s i| ≤ 1 / 2 := fun i => by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      all_goals nlinarith [hw s, sq_nonneg (w s 0), sq_nonneg (w s 1)]
    have hid : clampSquare (w s) = w s := by
      ext i
      have hb0 := abs_le.1 (hb 0)
      have hb1 := abs_le.1 (hb 1)
      fin_cases i <;> simp [clampSquare] <;>
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [hexp]
    simp only [g, hid, hψw, val_expChart]
    simp
  have hre : ∀ s, exp (θ (w s)).re * cos (θ (w s)).im = exp (4 * cos s) - exp (1 / 2) := fun s => by
    have := congrArg Complex.re (val s)
    simpa only [Complex.exp_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using this
  have him : ∀ s, exp (θ (w s)).re * sin (θ (w s)).im = 4 * sin s := fun s => by
    have := congrArg Complex.im (val s)
    simpa only [Complex.exp_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_add, add_zero] using this
  have pos := fun s => exp_pos (θ (w s)).re
  refine false_of_periodic_argument (a := fun s => (θ (w s)).im)
    (Complex.continuous_im.comp (hθ.comp hwc)) (by simp only [hwp]) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [(pos 0).ne'] using him 0
  · refine pos_of_mul_pos_right ?_ (pos 0).le
    rw [hre 0, cos_zero, sub_pos, exp_lt_exp]
    norm_num
  · simpa [(pos π).ne'] using him π
  · refine neg_of_mul_neg_right (?_ : exp (θ (w π)).re * _ < 0) (pos π).le
    rw [hre π, cos_pi, sub_neg, exp_lt_exp]
    norm_num
  · intro s hs
    refine pos_of_mul_pos_right ?_ (pos s).le
    rw [him s]
    linarith [sin_pos_of_pos_of_lt_pi hs.1 hs.2]
  · intro s hs
    refine neg_of_mul_neg_right (?_ : exp (θ (w s)).re * _ < 0) (pos s).le
    rw [him s]
    have := sin_pos_of_pos_of_lt_pi (x := s - π) (by linarith [hs.1]) (by linarith [hs.2])
    rw [sin_sub_pi] at this
    linarith

end Canon.Skein.Closure

end
