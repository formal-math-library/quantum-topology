import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.RealBounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Segment
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Saddle

/-!
# The bounds at the saddle of the reduced sum of `6₃`

On real arguments `π` times the real value is `2 Λ (π a) + 2 Λ (π b) + Λ (π c) + Λ (π (c - b))`.
Off a convex region around the saddle one of these terms is small enough for the value to stay
below `9/10`, which is below the saddle value.  On the region all four arguments lie in `(0, 1/2)`,
where the curvature is positive and at most the inverse of the argument; so the curvature form is
positive and the lines parallel to the imaginary axes stay below the level.

## Main definitions

* `VolumeConjecture.Expansion.SixThree.region`: the region.

## Main results

* `VolumeConjecture.Expansion.SixThree.saddleBounds`: the certified bounds.
-/

noncomputable section

open Set
open Canon (lobachevsky)
open Canon.FiveTwo (lobachevsky_monotoneOn lobachevsky_nonpos curvature curvature_one_sub
  curvature_neg curvature_nonneg curvature_le le_curvature)

namespace VolumeConjecture.Expansion.SixThree

/-- The region around the saddle, in the coordinates `(a, b, c)`. -/
def region : Set (Fin 3 → ℝ) :=
  {x | (13 / 200 ≤ x 0 ∧ x 0 ≤ 3 / 10) ∧ (13 / 200 ≤ x 1 ∧ x 1 ≤ 3 / 10) ∧ x 2 ≤ 37 / 100 ∧
    7 / 200 ≤ x 2 - x 1}

/-! ### Values of Lobachevsky's function -/

/-- Upper bounds at the sides of the region. -/
theorem lobachevsky_upper_values :
    lobachevsky (Real.pi * (13 / 200)) ≤ 39 / 100 ∧
    lobachevsky (Real.pi * (3 / 10)) ≤ 395 / 1000 ∧
    lobachevsky (Real.pi * (37 / 100)) ≤ 275 / 1000 ∧
    lobachevsky (Real.pi * (7 / 200)) ≤ 278 / 1000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Canon.lobachevsky_pi_mul_le (a := 2042 / 10000) (b := 204204 / 1000000)
      (r := -159 / 100) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (Canon.le_log_of_expSum_two (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le]))).trans (by norm_num)
  · refine (Canon.lobachevsky_pi_mul_le (a := 942477 / 1000000) (b := 942478 / 1000000)
      (r := -6 / 100) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (Canon.le_log_of_expSum (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le]))).trans (by norm_num)
  · refine (Canon.lobachevsky_pi_mul_le (a := 1162389 / 1000000) (b := 116239 / 100000)
      (r := 15 / 100) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (Canon.le_log_of_expSum (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le]))).trans (by norm_num)
  · have hlog : (-221 / 100 : ℝ) ≤ Real.log (109955 / 1000000) := by
      have h := Canon.le_log_of_expSum_two (r := -221 / 100 + 693148 / 1000000)
        (c := 2 * (109955 / 1000000)) (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le])
      rw [Real.log_mul two_ne_zero (by norm_num)] at h
      linarith [Real.log_two_lt_d9]
    refine (Canon.lobachevsky_pi_mul_le (a := 109955 / 1000000) (b := 109956 / 1000000)
      (by norm_num) (by linarith) (by linarith) (by norm_num) hlog).trans (by norm_num)

/-- Lower bounds near the saddle. -/
theorem lobachevsky_lower_values :
    5056 / 10000 ≤ lobachevsky (Real.pi * (1527 / 10000)) ∧
    4764 / 10000 ≤ lobachevsky (Real.pi * (277 / 2500)) ∧
    4846 / 10000 ≤ lobachevsky (Real.pi * (591 / 5000)) ∧
    4782 / 10000 ≤ lobachevsky (Real.pi * (2291 / 10000)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans (by norm_num) (Canon.le_lobachevsky_pi_mul (a := 479721 / 1000000)
      (b := 479722 / 1000000) (r := -7345 / 10000) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (Canon.log_le_of_expSum (by norm_num) (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le])) (by norm_num))
  · have hlog : Real.log (348089 / 1000000) ≤ (-10552 / 10000 : ℝ) := by
      have h := Canon.log_le_of_expSum (r := -10552 / 10000 + 693147 / 1000000)
        (c := 2 * (348089 / 1000000)) (by norm_num) (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le])
      rw [Real.log_mul two_ne_zero (by norm_num)] at h
      linarith [Real.log_two_gt_d9]
    refine le_trans (by norm_num) (Canon.le_lobachevsky_pi_mul (a := 348088 / 1000000)
      (b := 348089 / 1000000) (by norm_num) (by linarith) (by linarith)
      (by norm_num) hlog (by norm_num))
  · refine le_trans (by norm_num) (Canon.le_lobachevsky_pi_mul (a := 371336 / 1000000)
      (b := 371337 / 1000000) (r := -9906 / 10000) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (Canon.log_le_of_expSum (by norm_num) (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le])) (by norm_num))
  · refine le_trans (by norm_num) (Canon.le_lobachevsky_pi_mul (a := 719738 / 1000000)
      (b := 719739 / 1000000) (r := -3288 / 10000) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (Canon.log_le_of_expSum (by norm_num) (by norm_num [abs_le])
        (by norm_num [Canon.expSum, abs_le])) (by norm_num))

/-- Left of a point up to `1/6` the function is at most its value there. -/
theorem lobachevsky_le_of_le {p t : ℝ} (ht : 0 ≤ t) (htp : t ≤ p) (hp : p ≤ 1 / 6) :
    lobachevsky (Real.pi * t) ≤ lobachevsky (Real.pi * p) :=
  lobachevsky_monotoneOn.1
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    ⟨mul_nonneg Real.pi_pos.le (ht.trans htp), by nlinarith [Real.pi_pos]⟩
    (mul_le_mul_of_nonneg_left htp Real.pi_pos.le)

/-- Right of a point from `1/6` the function is at most a non-negative bound of its value
there. -/
theorem lobachevsky_le_of_ge {p t M : ℝ} (hp : 1 / 6 ≤ p) (hp' : p ≤ 1 / 2) (hpt : p ≤ t)
    (ht : t ≤ 1) (hM : lobachevsky (Real.pi * p) ≤ M) (hM0 : 0 ≤ M) :
    lobachevsky (Real.pi * t) ≤ M := by
  have hπ := Real.pi_pos
  rcases le_or_gt t (1 / 2) with h | h
  · exact (lobachevsky_monotoneOn.2 ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      (mul_le_mul_of_nonneg_left hpt hπ.le)).trans hM
  · exact (lobachevsky_nonpos (by nlinarith) (mul_le_of_le_one_right hπ.le ht)).trans hM0

/-! ### The data in closed form -/

/-- The real value. -/
theorem realValue_eq (x : Fin 3 → ℝ) :
    sumData.realValue x = (2 * lobachevsky (Real.pi * x 0) + 2 * lobachevsky (Real.pi * x 1) +
      lobachevsky (Real.pi * x 2) + lobachevsky (Real.pi * (x 2 - x 1))) / Real.pi := by
  show -∑ j : Fin 6, _ = _
  simp [sumData, DilogTerm.realArg, Fin.sum_univ_three, Fin.sum_univ_six, neg_add_eq_sub]
  rw [Canon.SixOne.lobachevsky_pi_mul_one_sub (x 0),
    Canon.SixOne.lobachevsky_pi_mul_one_sub (x 1)]
  ring

/-- The curvature form. -/
theorem form_eq (x y h : Fin 3 → ℝ) :
    sumData.form x y h = 2 * curvature (x 0) (y 0) * h 0 ^ 2 +
      2 * curvature (x 1) (y 1) * h 1 ^ 2 + curvature (x 2) (y 2) * h 2 ^ 2 +
        curvature (x 2 - x 1) (y 2 - y 1) * (h 2 - h 1) ^ 2 := by
  show -∑ j : Fin 6, _ = _
  simp [sumData, DilogTerm.realArg, DilogTerm.dir, Fin.sum_univ_three, Fin.sum_univ_six,
    neg_add_eq_sub, curvature_one_sub, curvature_neg]
  ring

/-- The slopes in the coordinate directions. -/
theorem slope_single (x : Fin 3 → ℝ) (y : ℝ) :
    sumData.slope x (Pi.single 0 y) = Real.pi * y * (2 * x 1) ∧
      sumData.slope x (Pi.single 1 y) =
        Real.pi * y * (2 * x 0 - x 1 + x 2 - 1 / 2) ∧
      sumData.slope x (Pi.single 2 y) = Real.pi * y * x 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · show -(∑ j : Fin 6, _) - _ = _
    simp [sumData, DilogTerm.realArg, DilogTerm.dir, Fin.sum_univ_three, Fin.sum_univ_six,
      Pi.single_apply]
    ring

/-! ### The region -/

/-- The region is convex. -/
theorem convex_region : Convex ℝ region := by
  rintro x ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩ y ⟨⟨e, e'⟩, ⟨f, f'⟩, g, g'⟩ s t hs ht hst
  obtain rfl : s = 1 - t := by linarith
  simp only [region, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The region is compact. -/
theorem isCompact_region : IsCompact region := by
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [region, ofPred_and]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
        (((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))).inter
            ((isClosed_le (by fun_prop) (by fun_prop)).inter
              (isClosed_le (by fun_prop) (by fun_prop))))
  · rintro x ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

/-- The open inequalities give the interior. -/
theorem mem_interior_region {x : Fin 3 → ℝ} (ha : 13 / 200 < x 0) (ha' : x 0 < 3 / 10)
    (hb : 13 / 200 < x 1) (hb' : x 1 < 3 / 10) (hc : x 2 < 37 / 100)
    (hd : 7 / 200 < x 2 - x 1) : x ∈ interior region := by
  refine mem_interior.2 ⟨{z | (13 / 200 < z 0 ∧ z 0 < 3 / 10) ∧ (13 / 200 < z 1 ∧ z 1 < 3 / 10) ∧
    z 2 < 37 / 100 ∧ 7 / 200 < z 2 - z 1}, ?_, ?_, ⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hd⟩
  · rintro z ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩
    exact ⟨⟨a.le, a'.le⟩, ⟨b.le, b'.le⟩, c.le, d.le⟩
  · simp only [ofPred_and]
    exact ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))).inter
        (((isOpen_lt (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (by fun_prop) (by fun_prop))).inter
            ((isOpen_lt (by fun_prop) (by fun_prop)).inter
              (isOpen_lt (by fun_prop) (by fun_prop))))

/-- On the region all arguments are in the unit interval. -/
theorem inner_region {x : Fin 3 → ℝ} (hx : x ∈ region) (j : Fin sumData.numTerms) :
    (sumData.term j).realArg x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩ := hx
  revert j
  show ∀ j : Fin 6, _
  intro j
  fin_cases j <;> simp [sumData, DilogTerm.realArg, Fin.sum_univ_three] <;> constructor <;>
    linarith

/-- Off the interior of the region the real value is below the level. -/
theorem realValue_lt {x : Fin 3 → ℝ} (hbox : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (harg : ∀ j, (sumData.term j).realArg x ∈ Icc (0 : ℝ) 1) (hx : x ∉ interior region) :
    sumData.realValue x < 9 / 10 := by
  obtain ⟨a0, a1⟩ := hbox 0
  obtain ⟨b0, b1⟩ := hbox 1
  obtain ⟨c0, c1⟩ := hbox 2
  have hd : 0 ≤ x 2 - x 1 ∧ x 2 - x 1 ≤ 1 := by
    have h := harg ⟨4, by decide⟩
    simpa [sumData, DilogTerm.realArg, Fin.sum_univ_three, neg_add_eq_sub] using h
  have hA := Canon.SixOne.lobachevsky_le_max a0 a1
  have hB := Canon.SixOne.lobachevsky_le_max b0 b1
  have hC := Canon.SixOne.lobachevsky_le_max c0 c1
  have hD := Canon.SixOne.lobachevsky_le_max hd.1 hd.2
  obtain ⟨u1, u2, u3, u4⟩ := lobachevsky_upper_values
  rw [realValue_eq, div_lt_iff₀ Real.pi_pos]
  have hπ := Real.pi_gt_d6
  rcases le_or_gt (x 0) (13 / 200) with h | h
  · linarith [lobachevsky_le_of_le a0 h (by norm_num)]
  rcases le_or_gt (3 / 10) (x 0) with h' | h'
  · linarith [lobachevsky_le_of_ge (by norm_num) (by norm_num) h' a1 u2 (by norm_num)]
  rcases le_or_gt (x 1) (13 / 200) with hb | hb
  · linarith [lobachevsky_le_of_le b0 hb (by norm_num)]
  rcases le_or_gt (3 / 10) (x 1) with hb' | hb'
  · linarith [lobachevsky_le_of_ge (by norm_num) (by norm_num) hb' b1 u2 (by norm_num)]
  rcases le_or_gt (37 / 100) (x 2) with hc | hc
  · linarith [lobachevsky_le_of_ge (by norm_num) (by norm_num) hc c1 u3 (by norm_num)]
  rcases le_or_gt (x 2 - x 1) (7 / 200) with hd' | hd'
  · linarith [lobachevsky_le_of_le hd.1 hd' (by norm_num)]
  exact absurd (mem_interior_region h h' hb hb' hc hd') hx

/-- A lower bound of the curvature near the region. -/
theorem one_div_eight_le_curvature {x y : ℝ} (hx : 3 / 100 ≤ x) (hx' : x ≤ 37 / 100)
    (hy : |y| ≤ 7 / 100) : 1 / 8 ≤ curvature x y := by
  refine le_trans ?_ (le_curvature (by linarith) (by linarith) hy)
  have hπ := Real.pi_pos
  have hs : 12 / 100 ≤ Real.sin (2 * Real.pi * x) := by
    rcases le_or_gt x (1 / 4) with h | h
    · have := Real.mul_le_sin (x := 2 * Real.pi * x) (by positivity) (by nlinarith)
      rw [show 2 / Real.pi * (2 * Real.pi * x) = 4 * x by field_simp; ring] at this
      linarith
    · have := Real.mul_le_sin (x := Real.pi - 2 * Real.pi * x) (by nlinarith) (by nlinarith)
      rw [Real.sin_pi_sub, show 2 / Real.pi * (Real.pi - 2 * Real.pi * x) = 2 - 4 * x by
        field_simp; ring] at this
      linarith
  set a := 2 * Real.pi * (7 / 100) with ha
  have h2 : Real.cosh a ≤ 112 / 100 := by
    have h1 : a ^ 2 / 2 ≤ 1 / 10 := by
      have : a ≤ 44 / 100 := by rw [ha]; linarith [Real.pi_lt_d4]
      have : 0 ≤ a := by positivity
      nlinarith
    refine (Real.cosh_le_exp_half_sq a).trans ((Real.exp_le_exp.2 h1).trans ?_)
    have := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at this
    linarith
  have hden : 0 < Real.cosh a - Real.cos (2 * Real.pi * x) :=
    Canon.FiveTwo.curvature_den_pos (by linarith) (by linarith) _
  rw [le_div_iff₀ hden]
  nlinarith [Real.pi_gt_d4, Real.neg_one_le_cos (2 * Real.pi * x)]

/-! ### The saddle -/

variable {u : ℂ}

/-- The real parts of the saddle. -/
def saddleRe (u : ℂ) (k : Fin 3) : ℝ := (saddleData.point u k).re

/-- The imaginary parts of the saddle. -/
def saddleIm (u : ℂ) (k : Fin 3) : ℝ := (saddleData.point u k).im

/-- The boxes of the saddle in decimal form. -/
theorem saddle_mem (hu : saddleRoot.IsRoot u) :
    (saddleRe u 0 ∈ Icc (1527 / 10000 : ℝ) (1528 / 10000) ∧
      saddleRe u 1 ∈ Icc (277 / 2500 : ℝ) (1109 / 10000) ∧
      saddleRe u 2 ∈ Icc (229 / 1000 : ℝ) (2291 / 10000) ∧
      saddleRe u 2 - saddleRe u 1 ∈ Icc (591 / 5000 : ℝ) (1183 / 10000)) ∧
    |saddleIm u 0| ≤ 609 / 10000 ∧ |saddleIm u 1| ≤ 1 / 100000 ∧
      |saddleIm u 2| ≤ 30425 / 1000000 ∧ |saddleIm u 2 - saddleIm u 1| ≤ 30435 / 1000000 := by
  have hr := fun k => re_saddle_mem hu k
  have hi := fun k => im_saddle_mem hu k
  obtain ⟨a, a'⟩ := hr 0
  obtain ⟨b, b'⟩ := hr 1
  obtain ⟨c, c'⟩ := hr 2
  obtain ⟨p, p'⟩ := hi 0
  obtain ⟨q, q'⟩ := hi 1
  obtain ⟨s, s'⟩ := hi 2
  norm_num [show reBox 0 = 20015 from rfl, show reBox 1 = 14525 from rfl,
    show reBox 2 = 30023 from rfl] at a a' b b' c c'
  norm_num [show imBox 0 = -63798 from rfl, show imBox 1 = -6 from rfl,
    show imBox 2 = -31902 from rfl] at p p' q q' s s'
  simp only [saddleRe, saddleIm, mem_Icc, abs_le]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith

/-- The saddle is in the interior of the region. -/
theorem saddleRe_mem_interior (hu : saddleRoot.IsRoot u) : saddleRe u ∈ interior region := by
  obtain ⟨⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, d, d'⟩, -⟩ := saddle_mem hu
  exact mem_interior_region (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- The form on the segment below the saddle, in its own direction. -/
theorem form_saddle_le (hu : saddleRoot.IsRoot u) (s : ℝ) :
    sumData.form (saddleRe u) (s • saddleIm u) (saddleIm u) ≤ 61 / 1000 := by
  obtain ⟨⟨⟨a, -⟩, ⟨b, b'⟩, ⟨c, c'⟩, d, d'⟩, p, q, r, t⟩ := saddle_mem hu
  have step : ∀ (X Y H l m : ℝ), 0 < l → l ≤ X → X < 1 / 2 → |H| ≤ m →
      curvature X Y * H ^ 2 ≤ 1 / l * m ^ 2 := fun X Y H l m hl hX hX' hH => by
    have hk := (curvature_le (hl.trans_le hX) hX' Y).trans (one_div_le_one_div_of_le hl hX)
    have hm : H ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg H) hH 2
    exact mul_le_mul hk hm (sq_nonneg H) (by positivity)
  have hA := step (saddleRe u 0) ((s • saddleIm u) 0) _ _ _ (by norm_num) a
    (by linarith [(saddle_mem hu).1.1.2]) p
  have hB := step (saddleRe u 1) ((s • saddleIm u) 1) _ _ _ (by norm_num) b (by linarith) q
  have hC := step (saddleRe u 2) ((s • saddleIm u) 2) _ _ _ (by norm_num) c (by linarith) r
  have hD := step (saddleRe u 2 - saddleRe u 1)
    ((s • saddleIm u) 2 - (s • saddleIm u) 1) _ _ _ (by norm_num) d (by linarith) t
  rw [form_eq]
  norm_num at hA hB hC hD ⊢
  linarith

/-- The saddle value is above the level. -/
theorem le_potential_saddle (hu : saddleRoot.IsRoot u) :
    9 / 10 ≤ (sumData.potential (complexPoint (saddleRe u) (saddleIm u))).re := by
  have hin : saddleRe u ∈ region := interior_subset (saddleRe_mem_interior hu)
  have h := sumData.realValue_le_of_critical (x := saddleRe u) (v := saddleIm u)
    (inner_region hin) (fun q => by
      rw [DilogData.lineDeriv_eq_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show sumData.gradient (complexPoint (saddleRe u) (saddleIm u)) i = 0 from
          gradient_saddle_eq_zero hu i, zero_mul])
    (fun s _ => form_saddle_le hu s)
  obtain ⟨⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, d, d'⟩, -⟩ := saddle_mem hu
  obtain ⟨l1, l2, l3, l4⟩ := lobachevsky_lower_values
  have m1 := lobachevsky_le_of_le (t := 1527 / 10000) (by norm_num) a (by linarith)
  have m2 := lobachevsky_le_of_le (t := 277 / 2500) (by norm_num) b (by linarith)
  have m3 := lobachevsky_le_of_le (t := 591 / 5000) (by norm_num) d (by linarith)
  have m4 : lobachevsky (Real.pi * (2291 / 10000)) ≤ lobachevsky (Real.pi * saddleRe u 2) :=
    lobachevsky_monotoneOn.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left c' Real.pi_pos.le)
  have hval : 93158 / 100000 ≤ sumData.realValue (saddleRe u) := by
    rw [realValue_eq, le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d6]
  linarith

/-- The lines parallel to the imaginary axes. -/
theorem line_lt {x : Fin 3 → ℝ} (hx : x ∈ region) (i : Fin 3) {y : ℝ} (hy : |y| = 1 / 50) :
    ∃ e, e - 2 * Real.pi * (1 / 50) < 9 / 10 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (sumData.potential (complexPoint x (s • Pi.single i y))).re ≤
        (1 - s) * sumData.realValue x + s * e := by
  have hin := inner_region hx
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩ := hx
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  have hy2 : y ^ 2 = 1 / 2500 := by rw [← sq_abs, hy]; norm_num
  have hval : sumData.realValue x ≤ 6 * (203 / 400) / Real.pi := by
    rw [realValue_eq]
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    linarith [Canon.SixOne.lobachevsky_le_max (a := x 0) (by linarith) (by linarith),
      Canon.SixOne.lobachevsky_le_max (a := x 1) (by linarith) (by linarith),
      Canon.SixOne.lobachevsky_le_max (a := x 2) (by linarith) (by linarith),
      Canon.SixOne.lobachevsky_le_max (a := x 2 - x 1) (by linarith) (by linarith)]
  have hval' : sumData.realValue x ≤ 96926 / 100000 := by
    refine hval.trans ?_
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have step : ∀ (X Y l : ℝ), 0 < l → l ≤ X → X < 1 / 2 → curvature X Y ≤ 1 / l :=
    fun X Y l hl hX hX' =>
      (curvature_le (hl.trans_le hX) hX' Y).trans (one_div_le_one_div_of_le hl hX)
  have hslope : sumData.slope x (Pi.single i y) ≤ Real.pi * (1 / 50) * (3 / 5) := by
    have key : ∀ t : ℝ, |t| ≤ 3 / 5 → Real.pi * y * t ≤ Real.pi * (1 / 50) * (3 / 5) :=
      fun t ht => by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, hy, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
    obtain ⟨h0, h1, h2⟩ := slope_single x y
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact h0 ▸ key _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact h1 ▸ key _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact h2 ▸ key _ (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨sumData.realValue x + sumData.slope x (Pi.single i y) + 12 / 1000, ?_,
    fun t ht => sumData.re_potential_segment_le (U := fun _ => 24 / 1000) (M := 1) hin
      (fun _ _ s _ => ?_) (fun _ _ => by norm_num) (fun k hk => ?_) one_pos ht⟩
  · nlinarith
  · rw [form_eq]
    fin_cases i <;> simp [hy2]
    · linarith [step (x 0) (s * y) _ (by norm_num) a (by linarith)]
    · linarith [step (x 1) (s * y) _ (by norm_num) b (by linarith),
        step (x 2 - x 1) (-(s * y)) _ (by norm_num) d (by linarith)]
    · linarith [step (x 2) (s * y) (1 / 10) (by norm_num) (by linarith) (by linarith),
        step (x 2 - x 1) (s * y) _ (by norm_num) d (by linarith)]
  · interval_cases k <;> norm_num [stepExcess]

/-- The form on the region, up to the height of the saddle. -/
theorem le_form (hu : saddleRoot.IsRoot u) {x : Fin 3 → ℝ} (hx : x ∈ region) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : Fin 3 → ℝ) :
    1 / 8 * ‖h‖ ^ 2 ≤ sumData.form x (s • saddleIm u) h := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩ := hx
  obtain ⟨-, p, q, r, t⟩ := saddle_mem hu
  have scale : ∀ w : ℝ, |w| ≤ 7 / 100 → |s * w| ≤ 7 / 100 := fun w hw => by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg w) hs.2).trans hw
  have kA := one_div_eight_le_curvature (x := x 0) (y := (s • saddleIm u) 0) (by linarith)
    (by linarith) (scale _ (by linarith))
  have kB := one_div_eight_le_curvature (x := x 1) (y := (s • saddleIm u) 1) (by linarith)
    (by linarith) (scale _ (by linarith))
  have kC := one_div_eight_le_curvature (x := x 2) (y := (s • saddleIm u) 2) (by linarith)
    (by linarith) (scale _ (by linarith))
  have kD := curvature_nonneg (x := x 2 - x 1) (by linarith) (by linarith)
    ((s • saddleIm u) 2 - (s • saddleIm u) 1)
  have hn : ‖h‖ ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
    have h0 : (0 : ℝ) ≤ h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by positivity
    refine (Real.le_sqrt (norm_nonneg _) h0).1 ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
  rw [form_eq]
  nlinarith [mul_le_mul_of_nonneg_right kA (sq_nonneg (h 0)),
    mul_le_mul_of_nonneg_right kB (sq_nonneg (h 1)),
    mul_le_mul_of_nonneg_right kC (sq_nonneg (h 2)), mul_nonneg kD (sq_nonneg (h 2 - h 1)),
    sq_nonneg (h 0), sq_nonneg (h 1)]

/-- **The bounds at the saddle.** -/
theorem saddleBounds (hu : saddleRoot.IsRoot u) :
    sumData.SaddleBounds (saddleRe u) (saddleIm u) region region (1 / 50) (1 / 8) (9 / 10) where
  isCompact := isCompact_region
  box := by
    rintro x ⟨⟨a, a'⟩, ⟨b, b'⟩, c, d⟩ i
    fin_cases i <;> simp <;> constructor <;> linarith
  inner _ hx := inner_region hx
  height_pos := by norm_num
  form_pos := by norm_num
  critical := gradient_saddle_eq_zero hu
  le_value := le_potential_saddle hu
  subset := subset_rfl
  convex := convex_region
  mem_interior := saddleRe_mem_interior hu
  outside _ hbox harg hx := realValue_lt hbox harg hx
  lines _ hx i _ hy := line_lt hx i hy
  plane _ hx hn := absurd hx hn
  concave _ hx _ hs h := le_form hu hx hs h

end VolumeConjecture.Expansion.SixThree

end
