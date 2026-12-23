import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Region

/-!
# A majorant of the continued rate of `7₂` that is convex along imaginary rays

In the arguments `n - s`, `t`, `s - t` the height of a term is replaced: left of the axis by its
chord in the real part, with an affine bound in the modulus of the imaginary part at the outer end;
right of `1/2` by Lobachevsky's function.  What is left is convex along each ray from a real point,
so bounds at the two ends of a ray bound the continued rate on it.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.majorant`

## Main results

* `upperRate_le_majorant`, `majorant_smul_le`, `majorant_zero_mono`
-/

noncomputable section

open Set
open scoped Real

namespace VolumeConjecture.Expansion

variable {a b c : ℝ}

/-- Over `[0, 1/2]` the height is least on the real line. -/
theorem termHeight_zero_le (ha : a ∈ Icc 0 (1 / 2)) (b : ℝ) :
    termHeight a 0 ≤ termHeight a b := by
  have h := (convexOn_termHeight ha).2 (mem_univ b) (mem_univ (-b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, termHeight_neg ⟨ha.1, by linarith [ha.2]⟩] at h
  rw [show 1 / 2 * b + 1 / 2 * -b = 0 by ring] at h
  linarith

/-- Over `[1/2, 1]` the height is greatest on the real line. -/
theorem termHeight_le_zero_right (ha : a ∈ Icc (1 / 2) 1) (b : ℝ) :
    termHeight a b ≤ termHeight a 0 := by
  have h := termHeight_zero_le (a := 1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ b
  rwa [termHeight_one_sub ⟨by linarith [ha.1], ha.2⟩,
    termHeight_one_sub ⟨by linarith [ha.1], ha.2⟩, neg_le_neg_iff] at h

/-- The height on the imaginary axis. -/
theorem termHeight_zero_left (b : ℝ) : termHeight 0 b = π * |b| / 2 := by
  have h := termHeight_neg_left (a := 0) ⟨le_rfl, by norm_num⟩ b
  rw [neg_zero] at h
  linarith

/-- Over `[0, 1/2]` the height is concave in the real part. -/
theorem concaveOn_termHeight_fst (b : ℝ) :
    ConcaveOn ℝ (Icc 0 (1 / 2)) fun a => termHeight a b := by
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  have hm : ∀ z ∈ Icc (0 : ℝ) (1 / 2), π * z ∈ Icc 0 (π / 2) := fun z hz =>
    ⟨mul_nonneg Real.pi_pos.le hz.1, by nlinarith [Real.pi_pos, hz.2]⟩
  have h := (WRT.FigureEightAsymptotics.strictConcaveOn_height (π * b)).concaveOn.2
    (hm x hx) (hm y hy) hp hq hpq
  simp only [smul_eq_mul, termHeight] at h ⊢
  rw [show π * (p * x + q * y) = p * (π * x) + q * (π * y) by ring, mul_div_assoc',
    mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Left of the axis the height lies below its chord. -/
theorem termHeight_le_chord (hc : c ∈ Ioo (-(1 / 2) : ℝ) 0) (ha : a ∈ Icc c 0) (b : ℝ) :
    termHeight a b ≤ a / c * termHeight c b + (1 - a / c) * (π * |b| / 2) := by
  have hθ : 0 ≤ a / c := div_nonneg_of_nonpos ha.2 hc.2.le
  have hθ' : a / c ≤ 1 := (div_le_one_of_neg hc.2).2 ha.1
  have h := (concaveOn_termHeight_fst b).2 (show -c ∈ Icc (0 : ℝ) (1 / 2) from
      ⟨by linarith [hc.2], by linarith [hc.1]⟩) (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    hθ (sub_nonneg.2 hθ') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, termHeight_zero_left, mul_neg,
    div_mul_cancel₀ a hc.2.ne] at h
  have ea := termHeight_neg_left (a := -a) ⟨by linarith [ha.2], by linarith [ha.1, hc.1]⟩ b
  have ec := termHeight_neg_left (a := -c) ⟨by linarith [hc.2], by linarith [hc.1]⟩ b
  rw [neg_neg] at ea ec
  rw [ea, ec]
  linarith

namespace SevenTwo

/-- The arguments `n - s`, `t`, `s - t`. -/
def argMap (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 - x 1, x 2, x 1 - x 2]

/-- The least values of the arguments on the polytope. -/
def lowEnd : Fin 3 → ℝ := ![-(9 / 64), -(9 / 64), -(23 / 256)]

/-- The bound of the height of one of the arguments `n - s`, `t`, `s - t`. -/
def argBound (c : ℝ) (l : ℝ × ℝ) (a b : ℝ) : ℝ :=
  if a < 0 then a / c * (l.1 + l.2 * |b|) + (1 - a / c) * (π * |b| / 2)
  else if a < 1 / 2 then termHeight a b else termHeight a 0

/-- The bound of the height of the argument `n`, which counts `-3` times. -/
def numBound (a b : ℝ) : ℝ := if a < 1 / 2 then -3 * termHeight a 0 else 3 * termHeight (1 - a) b

/-- The bilinear part of the continued rate, divided by `π`. -/
def linPart (a b : Fin 3 → ℝ) : ℝ :=
  b 0 * (a 0 - 3 * (a 0 + a 1 + a 2) + 3) +
    b 1 * (a 1 - 3 * (a 0 + a 1 + a 2) - 4 * (a 1 + a 2) - 4 * a 1 + 7) +
      b 2 * (a 2 - 3 * (a 0 + a 1 + a 2) - 4 * (a 1 + a 2) + 5)

/-- The majorant, `l j` being the affine bound at the least value of the argument `j`. -/
def majorant (l : Fin 3 → ℝ × ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  numBound (x 0) (y 0) + ∑ j, argBound (lowEnd j) (l j) (argMap x j) (argMap y j) +
    π * linPart (argMap x) (argMap y)

variable {l : Fin 3 → ℝ × ℝ} {x y : Fin 3 → ℝ}

theorem lowEnd_mem (j : Fin 3) : lowEnd j ∈ Ioo (-(1 / 2) : ℝ) 0 := by
  fin_cases j <;> norm_num [lowEnd]

theorem le_argBound {p : ℝ × ℝ} (hc : c ∈ Ioo (-(1 / 2) : ℝ) 0)
    (hp : termHeight c b ≤ p.1 + p.2 * |b|) (ha : a ∈ Icc c 1) :
    termHeight a b ≤ argBound c p a b := by
  rw [argBound]
  split_ifs with h h'
  · exact (termHeight_le_chord hc ⟨ha.1, h.le⟩ b).trans (add_le_add
      (mul_le_mul_of_nonneg_left hp (div_nonneg_of_nonpos h.le hc.2.le)) le_rfl)
  · exact le_rfl
  · exact termHeight_le_zero_right ⟨le_of_not_gt h', ha.2⟩ b

/-- The majorant bounds the continued rate. -/
theorem upperRate_le_majorant
    (hl : ∀ j b, termHeight (lowEnd j) b ≤ (l j).1 + (l j).2 * |b|)
    (hn : x 0 ∈ Icc (1 / 2 : ℝ) 1) (ha : ∀ j, argMap x j ∈ Icc (lowEnd j) 1) :
    sumData.upperRate (complexPoint x y) ≤ majorant l x y := by
  have h := fun j => le_argBound (lowEnd_mem j) (hl j (argMap y j)) (ha j)
  rw [upperRate_eq, majorant, Fin.sum_univ_three, numBound, if_neg (not_lt.2 hn.1),
    termHeight_one_sub ⟨by linarith [hn.1], hn.2⟩]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [argMap, linPart] at h0 h1 h2 ⊢
  linarith

theorem argBound_smul_le {p : ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    argBound c p a (s * b) ≤ (1 - s) * argBound c p a 0 + s * argBound c p a b := by
  simp only [argBound]
  split_ifs with h h'
  · rw [abs_mul, abs_of_nonneg hs.1, abs_zero]
    exact le_of_eq (by ring)
  · have := (convexOn_termHeight ⟨le_of_not_gt h, h'.le⟩).2 (mem_univ 0) (mem_univ b)
      (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa using this
  · exact le_of_eq (by ring)

theorem numBound_smul_le {s : ℝ} (ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    numBound a (s * b) ≤ (1 - s) * numBound a 0 + s * numBound a b := by
  simp only [numBound]
  split_ifs with h
  · exact le_of_eq (by ring)
  · have := (convexOn_termHeight (a := 1 - a) ⟨by linarith, by linarith⟩).2 (mem_univ 0)
      (mem_univ b) (sub_nonneg.2 hs.2) hs.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    linarith

/-- On a ray the majorant lies below the interpolation of its values at the ends. -/
theorem majorant_smul_le {s : ℝ} (hn : x 0 ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    majorant l x (s • y) ≤ (1 - s) * majorant l x 0 + s * majorant l x y := by
  have e : argMap (s • y) = s • argMap y := by
    funext j
    fin_cases j <;> simp [argMap, mul_sub]
  have e0 : argMap (0 : Fin 3 → ℝ) = 0 := by
    funext j
    fin_cases j <;> simp [argMap]
  simp only [majorant, e, e0, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three]
  have h0 := numBound_smul_le (b := y 0) hn hs
  have hj := fun j => argBound_smul_le (c := lowEnd j) (p := l j) (a := argMap x j)
    (b := argMap y j) hs
  have h1 := hj 0
  have h2 := hj 1
  have h3 := hj 2
  simp [linPart]
  linarith

/-- On the real points the majorant grows with the constants of the affine bounds. -/
theorem majorant_zero_mono {l' : Fin 3 → ℝ × ℝ} (h : ∀ j, (l j).1 ≤ (l' j).1) :
    majorant l x 0 ≤ majorant l' x 0 := by
  have e0 : argMap (0 : Fin 3 → ℝ) = 0 := by
    funext j
    fin_cases j <;> simp [argMap]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)) le_rfl
  simp only [argBound, e0, Pi.zero_apply, abs_zero, mul_zero, zero_div, add_zero]
  split_ifs with hneg
  · exact mul_le_mul_of_nonneg_left (h j) (div_nonneg_of_nonpos hneg.le (lowEnd_mem j).2.le)
  · exact le_rfl
  · exact le_rfl

end SevenTwo

end VolumeConjecture.Expansion

end
