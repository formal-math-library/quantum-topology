import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.OctahedronValue

/-!
# The octahedra of a double twist knot: the saddle has the largest value

The complement of the double twist knot `J(k, l)` consists of two ideal octahedra of the kind of the
twist knots, with shapes `s₁` and `s₂`.  The two bands give the equations

`(-s₁ s₂) ^ k = -(s₁ - 1) (s₂ - 1) / ((s₁ + 1) (s₂ + 1))` and
`s₁ / s₂ = ((s₁ + 1) (s₂ - 1) / ((s₁ - 1) (s₂ + 1))) ^ l`.

With `s = i exp (π i z)` their logarithms are the equations of the critical points of the potential
in some mode `(m, n)`.  The volume of an octahedron is concave in its angles, so the mode `(1, 1)`
has the largest value.  The modes with `m = 0` or `n = 0` belong to `s₁ s₂ = -1` and `s₁ = s₂`.

## Main definitions and results

* `KashaevVolumeConjecture.DoubleTwist.IsCritical`: the critical points of a mode.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.exists_shapes`, `exists_isCritical`: critical
  points and solutions of the equations.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.abs_octahedronValue_add_le`: every solution of the
  equations has at most the value of the saddle or of one regular octahedron.
-/

noncomputable section

open Complex Set KashaevVolumeConjecture.TwistKnots
open scoped Real ComplexConjugate

namespace KashaevVolumeConjecture.DoubleTwist

/-- The equations of the two octahedra of `J(k, l)` in the mode `(m, n)`. -/
structure IsCritical (k l m n : ℝ) (z₁ z₂ : ℂ) : Prop where
  /-- The first octahedron is positive. -/
  re_mem_fst : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  /-- The second octahedron is positive. -/
  re_mem_snd : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  /-- The equation of the first band. -/
  add_eq : innerSlope z₁ + innerSlope z₂ + π * I * k * (z₁ + z₂) = 2 * π * I * m
  /-- The equation of the second band. -/
  sub_eq : l * (innerSlope z₂ - innerSlope z₁) + π * I * (z₁ - z₂) = 2 * π * I * n

namespace IsCritical

variable {k l m n : ℝ} {z₁ z₂ w₁ w₂ : ℂ}

/-- The negatives of the octahedra in the other order. -/
theorem neg_swap (h : IsCritical k l m n z₁ z₂) : IsCritical k l (-m) n (-z₂) (-z₁) where
  re_mem_fst := ⟨by simpa using h.re_mem_snd.2, by simpa using neg_lt.1 h.re_mem_snd.1⟩
  re_mem_snd := ⟨by simpa using h.re_mem_fst.2, by simpa using neg_lt.1 h.re_mem_fst.1⟩
  add_eq := by
    rw [innerSlope_neg, innerSlope_neg]
    push_cast
    linear_combination -h.add_eq
  sub_eq := by
    rw [innerSlope_neg, innerSlope_neg]
    linear_combination h.sub_eq

/-- The octahedra in the other order. -/
theorem swap (h : IsCritical k l m n z₁ z₂) : IsCritical k l m (-n) z₂ z₁ where
  re_mem_fst := h.re_mem_snd
  re_mem_snd := h.re_mem_fst
  add_eq := by linear_combination h.add_eq
  sub_eq := by
    push_cast
    linear_combination -h.sub_eq

/-- The mode of the first band is not zero unless the octahedra are opposite. -/
theorem mode_fst_ne_zero (h : IsCritical k l m n z₁ z₂) (hne : z₁ + z₂ ≠ 0) : m ≠ 0 := by
  rintro rfl
  have h1 := re_innerSlope_sub_mul_conj_neg h.re_mem_fst h.neg_swap.re_mem_fst
    fun e => hne (by rw [e, neg_add_cancel])
  have h2 := h.add_eq
  rw [ofReal_zero, mul_zero] at h2
  rw [innerSlope_neg, sub_neg_eq_add, sub_neg_eq_add,
    show innerSlope z₁ + innerSlope z₂ = -π * I * k * (z₁ + z₂) by linear_combination h2,
    show -π * I * k * (z₁ + z₂) * conj (z₁ + z₂) = (-π * k * normSq (z₁ + z₂) : ℝ) * I by
      push_cast
      rw [← mul_conj]
      ring, re_ofReal_mul, I_re, mul_zero] at h1
  exact lt_irrefl _ h1

/-- The mode of the second band is not zero unless the octahedra are equal. -/
theorem mode_snd_ne_zero (h : IsCritical k l m n z₁ z₂) (hne : z₁ ≠ z₂) : n ≠ 0 := by
  rintro rfl
  have h1 := re_innerSlope_sub_mul_conj_neg h.re_mem_fst h.re_mem_snd hne
  have h2 := h.sub_eq
  rw [ofReal_zero, mul_zero] at h2
  have h3 : (l : ℂ) * ((innerSlope z₁ - innerSlope z₂) * conj (z₁ - z₂)) =
      (π * normSq (z₁ - z₂) : ℝ) * I := by
    push_cast
    rw [← mul_conj]
    linear_combination -conj (z₁ - z₂) * h2
  have h4 := congrArg re h3
  rw [re_ofReal_mul, re_ofReal_mul, I_re, mul_zero] at h4
  have hl : l = 0 := (mul_eq_zero.1 h4).resolve_right h1.ne
  rw [hl, ofReal_zero, zero_mul, zero_add] at h2
  exact hne (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)))

/-- Among the critical points the one of the mode `(1, 1)` has the largest value. -/
theorem shapeValue_add_le (hz : IsCritical k l m n z₁ z₂) (hw : IsCritical k l 1 1 w₁ w₂)
    (h₁ : (w₁ + w₂).im ≤ 0) (h₂ : (innerSlope w₁).re ≤ (innerSlope w₂).re) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : shapeValue z₁ + shapeValue z₂ ≤ shapeValue w₁ + shapeValue w₂ := by
  have hπ := Real.pi_pos
  have t₁ := shapeValue_le_tangent hz.re_mem_fst hw.re_mem_fst
  have t₂ := shapeValue_le_tangent hz.re_mem_snd hw.re_mem_snd
  have e₁ := congrArg re hw.add_eq
  have e₂ := congrArg re hw.sub_eq
  have e₃ := congrArg im hw.add_eq
  have e₄ := congrArg im hw.sub_eq
  have e₅ := congrArg im hz.add_eq
  have e₆ := congrArg im hz.sub_eq
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, ofReal_one, one_re, one_im] at e₁ e₂ e₃ e₄ e₅ e₆ h₁
  generalize innerSlope z₁ = a₁ at *
  generalize innerSlope z₂ = a₂ at *
  generalize innerSlope w₁ = b₁ at *
  generalize innerSlope w₂ = b₂ at *
  have key : π * (b₁.re * (z₁.re - w₁.re) + w₁.im * (a₁.im - b₁.im)) +
      π * (b₂.re * (z₂.re - w₂.re) + w₂.im * (a₂.im - b₂.im)) =
        π ^ 2 * (w₁.im + w₂.im) * (m - 1) + π * (b₁.re - b₂.re) * (n - 1) := by
    linear_combination π / 2 * (z₁.re - w₁.re + (z₂.re - w₂.re)) * e₁ -
      (a₁.im - b₁.im - (a₂.im - b₂.im)) / 2 * e₂ + π / 2 * (w₁.im + w₂.im) * (e₅ - e₃) +
      (b₁.re - b₂.re) / 2 * (e₆ - e₄)
  have h₃ := mul_nonneg (mul_nonneg (sq_nonneg π) (neg_nonneg.2 h₁)) (sub_nonneg.2 hm)
  have h₄ := mul_nonneg (mul_nonneg hπ.le (sub_nonneg.2 h₂)) (sub_nonneg.2 hn)
  linarith

end IsCritical

/-- A difference of two points of the strip is determined by its exponential. -/
theorem eq_zero_of_exp_eq_one {z : ℂ} (h₁ : -1 < z.re) (h₂ : z.re < 1)
    (h : cexp (π * I * z) = 1) : z = 0 := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  have h3 : z = (2 * n : ℝ) := by
    refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) ?_
    rw [hn]
    push_cast
    ring
  rw [h3, ofReal_re] at h₁ h₂
  have h4 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have h5 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  rw [h3, show n = 0 by omega]
  simp

section Exp

variable {k l : ℤ} {z₁ z₂ s₁ s₂ : ℂ} (hz₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
  (hz₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hs₁ : I * cexp (π * I * z₁) = s₁)
  (hs₂ : I * cexp (π * I * z₂) = s₂)
include hz₁ hz₂ hs₁ hs₂

/-- The equations of the bands and their logarithms. -/
theorem exp_eq_one_iff_shapes :
    (cexp (innerSlope z₁ + innerSlope z₂ + π * I * k * (z₁ + z₂)) = 1 ↔
      (-(s₁ * s₂)) ^ k = -((s₁ - 1) * (s₂ - 1)) / ((s₁ + 1) * (s₂ + 1))) ∧
    (cexp (l * (innerSlope z₂ - innerSlope z₁) + π * I * (z₁ - z₂)) = 1 ↔
      s₁ / s₂ = ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1))) ^ l) := by
  have hne : ∀ {s : ℂ}, 0 < s.im → s ≠ 0 ∧ s - 1 ≠ 0 ∧ s + 1 ≠ 0 := fun hs =>
    ⟨fun h => by simp [h] at hs, fun h => by simp [sub_eq_zero.1 h] at hs,
      fun h => by simp [eq_neg_of_add_eq_zero_left h] at hs⟩
  obtain ⟨h10, h11, h12⟩ := hne (hs₁ ▸ im_shape_pos hz₁)
  obtain ⟨h20, h21, h22⟩ := hne (hs₂ ▸ im_shape_pos hz₂)
  have hw : ∀ {z s : ℂ}, I * cexp (π * I * z) = s → cexp (π * I * z) = -I * s := fun hs => by
    rw [← hs]
    linear_combination cexp _ * I_sq
  constructor
  · rw [exp_add, exp_add, exp_innerSlope hz₁ hs₁, exp_innerSlope hz₂ hs₂,
      show π * I * k * (z₁ + z₂) = k * (π * I * z₁ + π * I * z₂) by ring, exp_int_mul, exp_add,
      hw hs₁, hw hs₂,
      show -I * s₁ * (-I * s₂) = -(s₁ * s₂) by linear_combination s₁ * s₂ * I_sq]
    generalize (-(s₁ * s₂)) ^ k = r
    rw [show I * (s₁ + 1) / (s₁ - 1) * (I * (s₂ + 1) / (s₂ - 1)) * r =
      -((s₁ + 1) * (s₂ + 1) * r / ((s₁ - 1) * (s₂ - 1))) by
        field_simp
        linear_combination r * I_sq]
    rw [neg_eq_iff_eq_neg, div_eq_iff (mul_ne_zero h11 h21), eq_div_iff (mul_ne_zero h12 h22)]
    constructor <;> intro h <;> linear_combination h
  · have e : cexp (innerSlope z₂ - innerSlope z₁) =
        ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1)))⁻¹ := by
      rw [exp_sub, exp_innerSlope hz₁ hs₁, exp_innerSlope hz₂ hs₂]
      field_simp
    have h0 : (s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1)) ≠ 0 :=
      div_ne_zero (mul_ne_zero h12 h21) (mul_ne_zero h11 h22)
    rw [exp_add, exp_int_mul, e, inv_zpow, mul_sub (π * I : ℂ), exp_sub, hw hs₁, hw hs₂,
      inv_mul_eq_one₀ (zpow_ne_zero _ h0), mul_div_mul_left _ _ (neg_ne_zero.2 I_ne_zero), eq_comm]

end Exp

/-- **The shapes of the octahedra** satisfy the equations of the bands in some mode. -/
theorem exists_isCritical {k l : ℤ} {s₁ s₂ : ℂ} (h₁ : 0 < s₁.im) (h₂ : 0 < s₂.im)
    (e₁ : (-(s₁ * s₂)) ^ k = -((s₁ - 1) * (s₂ - 1)) / ((s₁ + 1) * (s₂ + 1)))
    (e₂ : s₁ / s₂ = ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1))) ^ l) :
    ∃ (z₁ z₂ : ℂ) (m n : ℤ), IsCritical k l m n z₁ z₂ ∧ I * cexp (π * I * z₁) = s₁ ∧
      I * cexp (π * I * z₂) = s₂ := by
  obtain ⟨z₁, hz₁, hs₁⟩ := exists_coordinate h₁
  obtain ⟨z₂, hz₂, hs₂⟩ := exists_coordinate h₂
  obtain ⟨a₁, a₂⟩ := exp_eq_one_iff_shapes (k := k) (l := l) hz₁ hz₂ hs₁ hs₂
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (a₁.2 e₁)
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (a₂.2 e₂)
  refine ⟨z₁, z₂, m, n, ⟨hz₁, hz₂, ?_, ?_⟩, hs₁, hs₂⟩
  · push_cast
    rw [hm]
    ring
  · push_cast
    rw [hn]
    ring

/-- **The octahedra of a critical point** satisfy the equations of the bands. -/
theorem IsCritical.exists_shapes {k l m n : ℤ} {z₁ z₂ : ℂ} (h : IsCritical k l m n z₁ z₂)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ s₁ s₂ : ℂ, 0 < s₁.im ∧ 0 < s₂.im ∧ s₁ * s₂ ≠ -1 ∧ s₁ ≠ s₂ ∧
      (-(s₁ * s₂)) ^ k = -((s₁ - 1) * (s₂ - 1)) / ((s₁ + 1) * (s₂ + 1)) ∧
      s₁ / s₂ = ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1))) ^ l ∧
      octahedronValue s₁ + octahedronValue s₂ = shapeValue z₁ + shapeValue z₂ := by
  obtain ⟨h₁, h₂⟩ := exp_eq_one_iff_shapes (k := k) (l := l) h.re_mem_fst h.re_mem_snd rfl rfl
  have a := h.re_mem_fst
  have b := h.re_mem_snd
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine ⟨_, _, im_shape_pos a, im_shape_pos b, fun e => hm ?_, fun e => hn ?_, h₁.1 ?_, h₂.1 ?_,
    by rw [octahedronValue_shape, octahedronValue_shape]⟩
  · have e' : z₁ + z₂ = 0 := eq_zero_of_exp_eq_one (by rw [add_re]; linarith [a.1, b.1])
      (by rw [add_re]; linarith [a.2, b.2]) (by
        rw [mul_add, exp_add]
        linear_combination -e + cexp (π * I * z₁) * cexp (π * I * z₂) * I_sq)
    have h3 := h.add_eq
    rw [e', eq_neg_of_add_eq_zero_left e', innerSlope_neg, neg_add_cancel, mul_zero, add_zero,
      eq_comm, mul_eq_zero] at h3
    exact_mod_cast h3.resolve_left hπ
  · have e' : z₁ - z₂ = 0 := eq_zero_of_exp_eq_one (by rw [sub_re]; linarith [a.1, b.2])
      (by rw [sub_re]; linarith [a.2, b.1]) (by
        rw [mul_sub, exp_sub, mul_left_cancel₀ I_ne_zero e, div_self (exp_ne_zero _)])
    have h3 := h.sub_eq
    rw [e', sub_eq_zero.1 e', sub_self, mul_zero, mul_zero, add_zero, eq_comm, mul_eq_zero] at h3
    exact_mod_cast h3.resolve_left hπ
  · have := h.add_eq
    push_cast at this
    rw [this, exp_eq_one_iff]
    exact ⟨m, by ring⟩
  · have := h.sub_eq
    push_cast at this
    rw [this, exp_eq_one_iff]
    exact ⟨n, by ring⟩

/-- **The saddle has the largest value** among the positive octahedra with the equations of the two
bands, apart from those of the links in which one band is parabolic. -/
theorem IsCritical.octahedronValue_add_le {k l : ℤ} {w₁ w₂ : ℂ} (hw : IsCritical k l 1 1 w₁ w₂)
    (h₁ : (w₁ + w₂).im ≤ 0) (h₂ : (innerSlope w₁).re ≤ (innerSlope w₂).re) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.im) (hs₂ : 0 < s₂.im) (hmul : s₁ * s₂ ≠ -1) (hne : s₁ ≠ s₂)
    (e₁ : (-(s₁ * s₂)) ^ k = -((s₁ - 1) * (s₂ - 1)) / ((s₁ + 1) * (s₂ + 1)))
    (e₂ : s₁ / s₂ = ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1))) ^ l) :
    octahedronValue s₁ + octahedronValue s₂ ≤ shapeValue w₁ + shapeValue w₂ := by
  obtain ⟨z₁, z₂, m, n, hz, rfl, rfl⟩ := exists_isCritical hs₁ hs₂ e₁ e₂
  rw [octahedronValue_shape, octahedronValue_shape]
  have hm : m ≠ 0 := fun h => hz.mode_fst_ne_zero (fun h => hmul (by
    rw [eq_neg_of_add_eq_zero_left h, mul_neg, exp_neg, mul_mul_mul_comm, I_mul_I,
      inv_mul_cancel₀ (exp_ne_zero _), mul_one])) (by rw [h, Int.cast_zero])
  have hn : n ≠ 0 := fun h => hz.mode_snd_ne_zero (fun h => hne (by rw [h]))
    (by rw [h, Int.cast_zero])
  have key : ∀ {m n : ℤ} {z₁ z₂ : ℂ}, IsCritical k l m n z₁ z₂ → 0 < m → n ≠ 0 →
      shapeValue z₁ + shapeValue z₂ ≤ shapeValue w₁ + shapeValue w₂ := fun hz hm hn => by
    rcases hn.lt_or_gt with hn | hn
    · rw [add_comm (shapeValue _)]
      exact hz.swap.shapeValue_add_le hw h₁ h₂ (by exact_mod_cast hm)
        (by exact_mod_cast neg_pos.2 hn)
    · exact hz.shapeValue_add_le hw h₁ h₂ (by exact_mod_cast hm) (by exact_mod_cast hn)
  rcases hm.lt_or_gt with hm | hm
  · rw [add_comm (shapeValue _), ← shapeValue_neg z₁, ← shapeValue_neg z₂]
    exact key (m := -m) (n := n) (by exact_mod_cast hz.neg_swap) (neg_pos.2 hm) hn
  · exact key hz hm hn

/-- **Every solution of the equations of the two bands** has at most the value of the saddle or of a
single regular octahedron. -/
theorem IsCritical.abs_octahedronValue_add_le {k l : ℤ} {w₁ w₂ : ℂ} (hw : IsCritical k l 1 1 w₁ w₂)
    (h₁ : (w₁ + w₂).im ≤ 0) (h₂ : (innerSlope w₁).re ≤ (innerSlope w₂).re) {s₁ s₂ : ℂ}
    (hmul : s₁ * s₂ ≠ -1) (hne : s₁ ≠ s₂)
    (e₁ : (-(s₁ * s₂)) ^ k = -((s₁ - 1) * (s₂ - 1)) / ((s₁ + 1) * (s₂ + 1)))
    (e₂ : s₁ / s₂ = ((s₁ + 1) * (s₂ - 1) / ((s₁ - 1) * (s₂ + 1))) ^ l) :
    |octahedronValue s₁ + octahedronValue s₂| ≤
      max (shapeValue w₁ + shapeValue w₂) (shapeValue 0) := by
  have hneg : ∀ {s : ℂ}, s.im ≤ 0 → -octahedronValue s ∈ Icc 0 (shapeValue 0) := fun {s} hs => by
    rw [← octahedronValue_conj]
    exact octahedronValue_mem (by simpa using hs)
  rcases lt_or_ge 0 s₁.im with i₁ | i₁ <;> rcases lt_or_ge 0 s₂.im with i₂ | i₂
  · rw [abs_of_nonneg (add_nonneg (octahedronValue_mem i₁.le).1 (octahedronValue_mem i₂.le).1)]
    exact le_max_of_le_left (hw.octahedronValue_add_le h₁ h₂ i₁ i₂ hmul hne e₁ e₂)
  · have a₁ := octahedronValue_mem i₁.le
    have a₂ := hneg i₂
    exact le_max_of_le_right (abs_le.2 ⟨by linarith [a₁.1, a₂.2], by linarith [a₁.2, a₂.1]⟩)
  · have a₁ := hneg i₁
    have a₂ := octahedronValue_mem i₂.le
    exact le_max_of_le_right (abs_le.2 ⟨by linarith [a₁.2, a₂.1], by linarith [a₁.1, a₂.2]⟩)
  · have a₁ := hneg i₁
    have a₂ := hneg i₂
    rw [abs_of_nonpos (by linarith [a₁.1, a₂.1])]
    rcases i₁.eq_or_lt with j₁ | j₁
    · exact le_max_of_le_right (by linarith [(octahedronValue_mem j₁.ge).1, a₂.2])
    rcases i₂.eq_or_lt with j₂ | j₂
    · exact le_max_of_le_right (by linarith [(octahedronValue_mem j₂.ge).1, a₁.2])
    have := hw.octahedronValue_add_le h₁ h₂ (s₁ := conj s₁) (s₂ := conj s₂) (by simpa using j₁)
      (by simpa using j₂) (fun h => hmul (by simpa using congrArg conj h))
      (fun h => hne (by simpa using congrArg conj h)) (by simpa using congrArg conj e₁)
      (by simpa using congrArg conj e₂)
    rw [octahedronValue_conj, octahedronValue_conj, ← neg_add] at this
    exact le_max_of_le_left this

end KashaevVolumeConjecture.DoubleTwist

end
