import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Curvature
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Majorant

/-!
# The maximum on the contour of `7₂`

Along each segment of the contour from the saddle the continued rate has a second derivative below
a negative quadratic form, and its first derivative at the saddle vanishes.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.upperRate_contour_lt`
* `VolumeConjecture.Expansion.SevenTwo.exists_eventually_upperRate_contour_le`
* `VolumeConjecture.Expansion.SevenTwo.re_saddle_mem_interior`
-/

noncomputable section

open Complex Set Filter Topology
open scoped Real
open Canon.FiveTwo (le_add_of_deriv2_le)

namespace VolumeConjecture.Expansion.SevenTwo

/-- The form is negative definite. -/
theorem hessian_bound_le (a b c : ℝ) :
    57 / 10 * a ^ 2 + 54 / 10 * b ^ 2 - 41 / 10 * c ^ 2 - 107 / 10 * (a + b + c) ^ 2 +
      3 / 2 * π * (a ^ 2 + b ^ 2 + c ^ 2 - 3 * (a + b + c) ^ 2 - 4 * (b + c) ^ 2 - 4 * b ^ 2) ≤
      -(1 / 100) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have key : ∀ p ∈ ({3.1415, 3.1416} : Set ℝ),
      57 / 10 * a ^ 2 + 54 / 10 * b ^ 2 - 41 / 10 * c ^ 2 - 107 / 10 * (a + b + c) ^ 2 +
        3 / 2 * p * (a ^ 2 + b ^ 2 + c ^ 2 - 3 * (a + b + c) ^ 2 - 4 * (b + c) ^ 2 - 4 * b ^ 2) ≤
        -(1 / 100) * (a ^ 2 + b ^ 2 + c ^ 2) := fun p hp => by
    rcases hp with rfl | rfl <;> norm_num <;>
      nlinarith [sq_nonneg (a + 1723 / 1000 * (b + c)), sq_nonneg (b + 927 / 10000 * c),
        sq_nonneg c, sq_nonneg b, sq_nonneg a]
  rcases le_total 0 (a ^ 2 + b ^ 2 + c ^ 2 - 3 * (a + b + c) ^ 2 - 4 * (b + c) ^ 2 - 4 * b ^ 2)
    with h | h
  · have := key 3.1416 (by simp)
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le h]
  · have := key 3.1415 (by simp)
    nlinarith [mul_le_mul_of_nonpos_right Real.pi_gt_d4.le h]

variable {u : ℂ}

/-- The real parts at the saddle. -/
def saddleRe (u : ℂ) : Fin 3 → ℝ := fun k => (saddleData.point u k).re

/-- The imaginary parts at the saddle. -/
def saddleIm (u : ℂ) : Fin 3 → ℝ := fun k => (saddleData.point u k).im

theorem complexPoint_saddle (u : ℂ) :
    complexPoint (saddleRe u) (saddleIm u) = saddleData.point u :=
  funext fun k => by simp [saddleRe, saddleIm, re_add_im]

theorem saddle_arg_mem (hu : saddleRoot.IsRoot u) :
    saddleRe u 0 ∈ Ioo (1 / 2 : ℝ) (63 / 64) ∧
      saddleRe u 0 - saddleRe u 1 ∈ Ioo (1 / 5 : ℝ) (105 / 128) ∧
      saddleRe u 2 ∈ Ioo (1 / 5 : ℝ) (105 / 128) ∧
      saddleRe u 1 - saddleRe u 2 ∈ Ioo (1 / 20 : ℝ) (105 / 128) := by
  obtain ⟨r0, r0'⟩ := re_saddle_mem hu 0
  obtain ⟨r1, r1'⟩ := re_saddle_mem hu 1
  obtain ⟨r2, r2'⟩ := re_saddle_mem hu 2
  rw [show reBox 2 = 67738 from rfl] at r2 r2'
  norm_num [reBox] at r0 r0' r1 r1' r2 r2'
  simp only [saddleRe, mem_Ioo]
  and_intros <;> linarith

/-- The saddle's real part is interior to the polytope. -/
theorem re_saddle_mem_interior (hu : saddleRoot.IsRoot u) :
    (fun k => (saddleData.point u k).re) ∈ interior region := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, d, d'⟩ := saddle_arg_mem hu
  simp only [saddleRe] at a a' b b' c c' d d'
  exact mem_interior_region ⟨a, a'⟩ ⟨by linarith, b'⟩ ⟨by linarith, c'⟩ ⟨by linarith, d'⟩

/-- The imaginary part on the contour of an argument is affine in its real part. -/
theorem offset_mem (hu : saddleRoot.IsRoot u) :
    (∀ j : Fin 3,
      ((contourOffset j.castSucc).1 : ℝ) ≤
          (argMap (saddleIm u) j - 3 / 4 * argMap (saddleRe u) j) * 2 ^ 20 ∧
        (argMap (saddleIm u) j - 3 / 4 * argMap (saddleRe u) j) * 2 ^ 20 ≤
          (contourOffset j.castSucc).2) ∧
      ((contourOffset (Fin.last 3)).1 : ℝ) ≤ (saddleIm u 0 - 3 / 4 * saddleRe u 0) * 2 ^ 20 ∧
        (saddleIm u 0 - 3 / 4 * saddleRe u 0) * 2 ^ 20 ≤ (contourOffset (Fin.last 3)).2 := by
  obtain ⟨r0, r0'⟩ := re_saddle_mem hu 0
  obtain ⟨r1, r1'⟩ := re_saddle_mem hu 1
  obtain ⟨r2, r2'⟩ := re_saddle_mem hu 2
  obtain ⟨i0, i0'⟩ := im_saddle_mem hu 0
  obtain ⟨i1, i1'⟩ := im_saddle_mem hu 1
  obtain ⟨i2, i2'⟩ := im_saddle_mem hu 2
  rw [show reBox 2 = 67738 from rfl] at r2 r2'
  rw [show imBox 2 = -104237 from rfl] at i2 i2'
  norm_num [reBox] at r0 r0' r1 r1' r2 r2'
  norm_num [imBox] at i0 i0' i1 i1' i2 i2'
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> constructor <;>
      simp [contourOffset, planeOffset, reBox, imBox, argMap, saddleRe, saddleIm] <;> linarith
  · constructor <;>
      simp [contourOffset, planeOffset, reBox, imBox, saddleRe, saddleIm, Fin.last] <;> linarith

/-- A term of the continued rate on a segment of the contour, with its first two derivatives. -/
theorem segment_term (j : Fin 4) {β p q : ℝ}
    (hβ : ((contourOffset j).1 : ℝ) ≤ β * 2 ^ 20 ∧ β * 2 ^ 20 ≤ (contourOffset j).2) {t : ℝ}
    (ha : (argStart j : ℝ) / 256 ≤ p + t * q) (ha' : p + t * q ≤ (argStop j : ℝ) / 256) :
    HasDerivAt (fun s => lineHeight (3 / 4) β (p + s * q))
        (lineSlope (3 / 4) β (p + t * q) * q) t ∧
      HasDerivAt (fun s => lineSlope (3 / 4) β (p + s * q) * q)
        (lineCurvature (3 / 4) β (p + t * q) * q * q) t ∧
      (argWeight j : ℝ) * (lineCurvature (3 / 4) β (p + t * q) * q * q) ≤
        (weightBound j : ℝ) / 10 * q ^ 2 := by
  set a := p + t * q with ha_def
  have hmem : a ∈ Ioo (-(1 / 2) : ℝ) 1 := by
    fin_cases j <;> simp [argStart, argStop] at ha ha' <;> constructor <;> linarith
  have hne : 0 < a ∨ β + 3 / 4 * a ≠ 0 := by
    rcases lt_or_ge 0 a with h | h
    · exact .inl h
    refine .inr ?_
    fin_cases j <;> simp [contourOffset, planeOffset, reBox, imBox] at hβ <;>
      simp [argStart] at ha <;> intro e <;> linarith
  have hl : HasDerivAt (fun s => p + s * q) q t := by
    simpa using ((hasDerivAt_id t).mul_const q).const_add p
  have hD : 0 < Real.cosh (2 * π * (β + 3 / 4 * a)) - Real.cos (2 * π * a) := by
    rcases hne with h | h
    · exact Canon.FiveTwo.curvature_den_pos h hmem.2 _
    · have : 1 < Real.cosh (2 * π * (β + 3 / 4 * a)) :=
        Real.one_lt_cosh.2 (mul_ne_zero Real.two_pi_pos.ne' h)
      linarith [Real.cos_le_one (2 * π * a)]
  have h1 := hasDerivAt_lineHeight (k := 3 / 4) (β := β) hmem hne
  have h2 := hasDerivAt_lineSlope (k := 3 / 4) (β := β) hmem hne
  refine ⟨?_, ?_, ?_⟩
  · exact HasDerivAt.comp (h₂ := lineHeight (3 / 4) β) t h1 hl
  · exact (HasDerivAt.comp (h₂ := lineSlope (3 / 4) β) t h2 hl).mul_const q
  have := mul_le_mul_of_nonneg_right (weight_mul_lineCurvature_le j hβ ha ha' hD) (sq_nonneg q)
  linarith

/-- The bilinear part on a segment of the contour has an affine derivative. -/
theorem exists_segment_linPart (A B q : Fin 3 → ℝ) :
    ∃ K : ℝ, ∀ t : ℝ, HasDerivAt (fun s => linPart (A + s • q) (B + s • ((3 / 4 : ℝ) • q)))
      (K + 2 * t * (3 / 4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 3 * (q 0 + q 1 + q 2) ^ 2 -
        4 * (q 1 + q 2) ^ 2 - 4 * q 1 ^ 2))) t := by
  set K := linPart A (B + (3 / 4 : ℝ) • q) - linPart A B + linPart (A + q) B - linPart A B
  set Q := 3 / 4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 3 * (q 0 + q 1 + q 2) ^ 2 -
    4 * (q 1 + q 2) ^ 2 - 4 * q 1 ^ 2)
  have e : (fun s => linPart (A + s • q) (B + s • ((3 / 4 : ℝ) • q))) =
      fun s => linPart A B + s * K + s ^ 2 * Q := by
    funext s
    simp [K, Q, linPart]
    ring
  refine ⟨K, fun t => ?_⟩
  rw [e]
  refine ((((hasDerivAt_id t).mul_const K).const_add _).add
    ((hasDerivAt_pow 2 t).mul_const Q)).congr_deriv ?_
  simp

/-- The continued rate on the contour in the slope variable. -/
theorem upperRate_contour_eq (u : ℂ) (x : Fin 3 → ℝ) :
    sumData.upperRate (complexPoint x (contour u x)) =
      -3 * lineHeight (3 / 4) (saddleIm u 0 - 3 / 4 * saddleRe u 0) (x 0) +
        ∑ j, lineHeight (3 / 4) (argMap (saddleIm u) j - 3 / 4 * argMap (saddleRe u) j)
          (argMap x j) + π * linPart (argMap x) (argMap (contour u x)) := by
  rw [upperRate_eq, Fin.sum_univ_three]
  simp [lineHeight, argMap, linPart, contour, saddleRe, saddleIm]
  ring_nf

/-- **The maximum on the contour**, with the quadratic margin. -/
theorem upperRate_contour_le (hu : saddleRoot.IsRoot u) {x : Fin 3 → ℝ} (hx : x ∈ region) :
    sumData.upperRate (complexPoint x (contour u x)) ≤
      (sumData.potential (saddleData.point u)).re -
        1 / 200 * ∑ j, (argMap x j - argMap (saddleRe u) j) ^ 2 := by
  set x₀ := saddleRe u with hx₀
  set v := saddleIm u with hv
  set h := x - x₀ with hh
  set A := argMap x₀ with hA
  set q := argMap h with hq
  set β : Fin 3 → ℝ := fun j => argMap v j - 3 / 4 * A j with hβ
  set β₀ := v 0 - 3 / 4 * x₀ 0 with hβ₀
  obtain ⟨hoff, hoff₀⟩ := offset_mem hu
  obtain ⟨⟨n1, n2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := saddle_arg_mem hu
  obtain ⟨⟨m1, m2⟩, ⟨d1, d2⟩, ⟨f1, f2⟩, g1, g2⟩ := hx
  -- the rate along the segment and its derivatives
  set φ : ℝ → ℝ := fun t =>
    sumData.upperRate (complexPoint (x₀ + t • h) (contour u (x₀ + t • h))) with hφ
  obtain ⟨K, hL⟩ := exists_segment_linPart A (argMap v) q
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      ((argStart (Fin.last 3) : ℝ) / 256 ≤ x₀ 0 + t * h 0 ∧
        x₀ 0 + t * h 0 ≤ (argStop (Fin.last 3) : ℝ) / 256) ∧
      ∀ j : Fin 3, (argStart j.castSucc : ℝ) / 256 ≤ A j + t * q j ∧
        A j + t * q j ≤ (argStop j.castSucc : ℝ) / 256 := fun t ht => by
    have key : ∀ {l r a b : ℝ}, l ≤ a → a ≤ r → l ≤ b → b ≤ r →
        l ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ r := fun h1 h2 h3 h4 => by
      constructor <;> nlinarith [ht.1, ht.2]
    refine ⟨?_, fun j => ?_⟩
    · simpa [argStart, argStop, hh, Fin.last] using
        key (l := 128 / 256) (r := 252 / 256) (a := x₀ 0)
        (b := x 0) (by linarith) (by linarith) (by linarith) (by linarith)
    · have e : q j = argMap x j - A j := by
        fin_cases j <;> simp [hq, hh, hA, argMap] <;> ring
      rw [e]
      fin_cases j <;> simp [argStart, argStop, hA, argMap] <;>
        exact key (by linarith) (by linarith) (by linarith) (by linarith)
  have hn := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    segment_term (Fin.last 3) hoff₀ (hmem t ht).1.1 (hmem t ht).1.2
  have ha := fun t (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) =>
    segment_term j.castSucc (hoff j) ((hmem t ht).2 j).1 ((hmem t ht).2 j).2
  set φ' : ℝ → ℝ := fun t => -3 * (lineSlope (3 / 4) β₀ (x₀ 0 + t * h 0) * h 0) +
    ∑ j, lineSlope (3 / 4) (β j) (A j + t * q j) * q j +
    π * (K + 2 * t * (3 / 4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 3 * (q 0 + q 1 + q 2) ^ 2 -
      4 * (q 1 + q 2) ^ 2 - 4 * q 1 ^ 2))) with hφ'
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
    refine ((((hn t ht).1.const_mul (-3)).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (ha t ht j).1)).add ((hL t).const_mul π)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
    have e1 : argMap (x₀ + s • h) = A + s • q := by
      funext j
      fin_cases j <;> simp [hA, hq, argMap] <;> ring
    have e2 : argMap (contour u (x₀ + s • h)) = argMap v + s • ((3 / 4 : ℝ) • q) := by
      funext j
      fin_cases j <;> simp [hv, hq, hx₀, argMap, contour, saddleRe, saddleIm] <;> ring
    simp only [hφ, upperRate_contour_eq, Pi.add_apply, e1, e2]
    rfl
  set φ'' : ℝ → ℝ := fun t => -3 * (lineCurvature (3 / 4) β₀ (x₀ 0 + t * h 0) * h 0 * h 0) +
    ∑ j, lineCurvature (3 / 4) (β j) (A j + t * q j) * q j * q j +
    π * (3 / 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 3 * (q 0 + q 1 + q 2) ^ 2 -
      4 * (q 1 + q 2) ^ 2 - 4 * q 1 ^ 2)) with hφ''
  have hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht => by
    refine ((((hn t ht).2.1.const_mul (-3)).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (ha t ht j).2.1)).add (((((hasDerivAt_id t).const_mul 2).mul_const _).const_add K).const_mul
        π)).congr_deriv ?_
    simp [hφ'']
    ring
  -- critical at the saddle
  have hdom : complexPoint x₀ v ∈ sumData.domain := by
    refine sumData.complexPoint_mem_domain (fun j => ?_) _
    have : (sumData.term j).realArg x₀ = _ := realArg_eq x₀ j
    rw [this]
    change Fin 4 at j
    fin_cases j <;> constructor <;> simp <;> linarith
  have h0 : φ' 0 = 0 := by
    set w : Fin 3 → ℂ := complexPoint h ((3 / 4 : ℝ) • h)
    have hz : complexPoint x₀ v + ((0 : ℝ) : ℂ) • w = complexPoint x₀ v := by simp
    have hline := (sumData.hasDerivAt_re_line (z := complexPoint x₀ v) (q := w) (s := 0)
      (by rw [hz]; exact hdom)).1
    rw [hz, sumData.lineDeriv_eq_sum] at hline
    have hg : ∀ i, sumData.gradient (complexPoint x₀ v) i = 0 := gradient_saddle_eq_zero hu
    simp only [hg, zero_mul, Finset.sum_const_zero, zero_re] at hline
    refine (hd 0 (left_mem_Icc.2 zero_le_one)).unique (hline.congr_of_eventuallyEq ?_)
    have ev : ∀ᶠ s : ℝ in 𝓝 0, complexPoint x₀ v + (s : ℂ) • w ∈ sumData.domain :=
      (show Continuous fun s : ℝ => complexPoint x₀ v + (s : ℂ) • w by
        fun_prop).continuousAt.eventually_mem
        (sumData.isOpen_domain.mem_nhds (by rw [hz]; exact hdom))
    filter_upwards [ev] with s hs
    have e : complexPoint (x₀ + s • h) (contour u (x₀ + s • h)) =
        complexPoint x₀ v + (s : ℂ) • w := by
      funext i
      simp [w, hv, hx₀, contour, saddleRe, saddleIm]
      linear_combination re_add_im (saddleData.point u i)
    simp only [hφ]
    rw [e, sumData.upperRate_eq_re_potential hs]
  have hend := le_add_of_deriv2_le (K := -(1 / 100) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) hd hd'
    fun t ht => by
    have k0 := (hn t ht).2.2
    have k1 := fun j => (ha t ht j).2.2
    have k := hessian_bound_le (q 0) (q 1) (q 2)
    have e : h 0 = q 0 + q 1 + q 2 := by simp [hq, argMap]
    have k10 := k1 0
    have k11 := k1 1
    have k12 := k1 2
    simp [argWeight, weightBound, Fin.last] at k0 k10 k11 k12
    simp only [hφ'', Fin.sum_univ_three]
    rw [e] at k0 ⊢
    linarith
  have hs : φ 0 = (sumData.potential (saddleData.point u)).re := by
    have e : contour u x₀ = v := by
      funext i
      simp [contour, hx₀, hv, saddleRe, saddleIm]
    simp only [hφ, zero_smul, add_zero]
    rw [e, sumData.upperRate_eq_re_potential hdom, complexPoint_saddle]
  simp only [h0, hs, add_zero] at hend
  rw [show φ 1 = sumData.upperRate (complexPoint x (contour u x)) by simp [hφ, hh]] at hend
  have e : ∀ j, argMap x j - A j = q j := fun j => by
    fin_cases j <;> simp [hA, hq, hh, argMap] <;> ring
  rw [Fin.sum_univ_three, e, e, e]
  linarith

/-- The squares of the changes of the arguments bound the square of the norm. -/
theorem norm_sq_le_sum (x y : Fin 3 → ℝ) :
    ‖x - y‖ ^ 2 ≤ 3 * ∑ j, (argMap x j - argMap y j) ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [argMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set S := (x 0 - x 1 - (y 0 - y 1)) ^ 2 + (x 2 - y 2) ^ 2 + (x 1 - x 2 - (y 1 - y 2)) ^ 2
  have hS : 0 ≤ 3 * S := by positivity
  rw [← Real.sq_sqrt hS]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => ?_) 2
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  fin_cases i <;> simp [S] <;>
    nlinarith [sq_nonneg (x 0 - x 1 - (y 0 - y 1) - (x 2 - y 2)),
      sq_nonneg (x 0 - x 1 - (y 0 - y 1) - (x 1 - x 2 - (y 1 - y 2))),
      sq_nonneg (x 1 - x 2 - (y 1 - y 2) - (x 2 - y 2))]

/-- **On the contour** the continued rate is below the saddle value away from the saddle. -/
theorem upperRate_contour_lt (hu : saddleRoot.IsRoot u) {x : Fin 3 → ℝ} (hx : x ∈ region)
    (hne : x ≠ fun k => (saddleData.point u k).re) :
    sumData.upperRate (complexPoint x (contour u x)) <
      (sumData.potential (saddleData.point u)).re := by
  have hpos : 0 < ‖x - saddleRe u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := upperRate_contour_le hu hx
  have h2 := norm_sq_le_sum x (saddleRe u)
  nlinarith

/-- **Near the saddle** the drop on the contour is at least quadratic. -/
theorem exists_eventually_upperRate_contour_le (hu : saddleRoot.IsRoot u) :
    ∃ c > 0, ∀ᶠ x in 𝓝 (fun k => (saddleData.point u k).re),
      sumData.upperRate (complexPoint x (contour u x)) ≤
        (sumData.potential (saddleData.point u)).re -
          c * ‖x - fun k => (saddleData.point u k).re‖ ^ 2 := by
  refine ⟨1 / 600, by norm_num, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (re_saddle_mem_interior hu)] with x hx
  have h1 := upperRate_contour_le hu hx
  have h2 := norm_sq_le_sum x (saddleRe u)
  change _ ≤ _ - 1 / 600 * ‖x - saddleRe u‖ ^ 2
  linarith

end VolumeConjecture.Expansion.SevenTwo

end
