/-
The saddle of the potential of the surgeries on the figure-eight knot.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SurgeryShapes
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Mathlib.Analysis.Convex.Deriv

/-!
# The saddle of the potential

For `5 ≤ |p|` the potential has exactly one saddle over the square.  It comes from the shapes
`z = 1 / (1 - exp (2iα))`, `w = 1 / (1 - exp (2iβ))` of the filled gluing equations: the parameter
of the strip is `lobDeriv α` and the meridian is `i (α - β)`.  The saddle is unique because the
derivative of the potential is strictly monotone over the square.

## Main results

* `WRT.FigureEightAsymptotics.exists_isSaddle`: existence, with the link to the shapes.
* `WRT.FigureEightAsymptotics.IsSaddle.unique`, `IsSaddle.mirror`: uniqueness and mirror image.
* `WRT.FigureEightAsymptotics.IsSaddle.im_signs`: the signs at a saddle for `5 ≤ p`.
* `WRT.FigureEightAsymptotics.IsSaddle.re_potential_lt_of_ne`: the saddle is the top of its
  horizontal section.
* `WRT.FigureEightAsymptotics.IsSaddle.re_lob_add_lt`: the bound by the real line.
-/

noncomputable section

open Complex Canon.QuantumDilog
open scoped Real ComplexConjugate

namespace WRT.FigureEightAsymptotics

variable {p : ℤ} {α β z z' : ℂ}

/-- The derivative of `lob` has imaginary part in `(-π, π)`. -/
theorem abs_im_lobDeriv_lt (h0 : 0 < α.re) (h1 : α.re < π) : |(lobDeriv α).im| < π := by
  have h : |arg (2 * sin α)| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using re_sin_pos h0 h1))
  rw [lobDeriv_eq h0 h1]
  simp only [neg_mul, neg_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, log_im, abs_neg,
    abs_mul, Nat.abs_ofNat]
  linarith

/-- The derivative of `lob` commutes with conjugation. -/
theorem lobDeriv_conj (h0 : 0 < α.re) (h1 : α.re < π) : lobDeriv (conj α) = conj (lobDeriv α) := by
  have hs : arg (2 * sin α) ≠ π := fun h => by
    have := (abs_arg_lt_pi_div_two_iff (z := 2 * sin α)).2
      (Or.inl (by simpa using re_sin_pos h0 h1))
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  rw [lobDeriv_eq h0 h1, lobDeriv_eq (by simpa using h0) (by simpa using h1),
    sin_conj, map_mul, map_neg, map_ofNat, ← log_conj _ hs, map_mul, map_ofNat]

/-- On the real interval the derivative of `lob` is real. -/
theorem lobDeriv_im_eq_zero {x : ℝ} (h0 : 0 < x) (h1 : x < π) : (lobDeriv x).im = 0 := by
  have h := lobDeriv_conj (α := (x : ℂ)) (by simpa using h0) (by simpa using h1)
  rw [conj_ofReal] at h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- Over `(0, π/2)` the cotangent has positive real part. -/
theorem re_cot_pos (h0 : 0 < z.re) (h1 : z.re < π / 2) : 0 < (Complex.cot z).re := by
  have hpi := Real.pi_pos
  have hne : sin z ≠ 0 := fun h => by simpa [h] using re_sin_pos h0 (by linarith)
  rw [cot_eq_cos_div_sin, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hne)
  rw [← re_add_im z, re_sin_add_mul_I, im_sin_add_mul_I, cos_add_mul_I]
  simp [sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re, mul_re, mul_im]
  nlinarith [Real.cosh_sq_sub_sinh_sq z.im, mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)]

/-- Over the square the derivative of `lob` is strictly monotone downwards. -/
theorem re_lobDeriv_sub_mul_conj_neg (hz : z.re ∈ Set.Ioo 0 (π / 2))
    (hz' : z'.re ∈ Set.Ioo 0 (π / 2)) (hne : z ≠ z') :
    ((lobDeriv z' - lobDeriv z) * conj (z' - z)).re < 0 := by
  set g : ℝ → ℝ := fun s => (lobDeriv (z + s * (z' - z)) * conj (z' - z)).re
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (z + (s : ℂ) * (z' - z)).re ∈ Set.Ioo 0 (π / 2) := fun s hs => by
    have h := (convex_Ioo 0 (π / 2)).add_smul_sub_mem hz hz' hs
    simpa using h
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (-2 * Complex.cot (z + s * (z' - z)) * (z' - z) *
        conj (z' - z)).re s := fun s hs => by
    have h := hmem s hs
    have hl : HasDerivAt (fun w : ℂ => z + w * (z' - z)) (z' - z) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (z' - z)).const_add z
    exact (((hasDerivAt_lobDeriv h.1 (by linarith [h.2, Real.pi_pos])).comp (s : ℂ) hl
      ).mul_const (conj (z' - z))).real_of_complex
  have hanti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs' := Set.Ioo_subset_Icc_self hs
    rw [(hd s hs').deriv, mul_assoc, mul_conj, re_mul_ofReal]
    exact mul_neg_of_neg_of_pos
      (by simpa using re_cot_pos (hmem s hs').1 (hmem s hs').2)
      (normSq_pos.2 (sub_ne_zero.2 hne.symm))
  have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) one_pos
  simp only [g, ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at this
  rw [sub_mul, sub_re]
  linarith

/-- The monotonicity, also for equal points. -/
theorem re_lobDeriv_sub_mul_conj_nonpos (hz : z.re ∈ Set.Ioo 0 (π / 2))
    (hz' : z'.re ∈ Set.Ioo 0 (π / 2)) :
    ((lobDeriv z' - lobDeriv z) * conj (z' - z)).re ≤ 0 := by
  rcases eq_or_ne z z' with rfl | h
  · simp
  · exact (re_lobDeriv_sub_mul_conj_neg hz hz' h).le

namespace IsSaddle

/-- The saddle is unique. -/
theorem unique {α' β' : ℂ} (h : IsSaddle p α β) (h' : IsSaddle p α' β') :
    α' = α ∧ β' = β := by
  have hsum : ((lobDeriv α' - lobDeriv α) * conj (α' - α)).re +
      ((lobDeriv β' - lobDeriv β) * conj (β' - β)).re = 0 := by
    have e1 : lobDeriv α' - lobDeriv α = I * p / 2 * ((β' - α') - (β - α)) := by
      linear_combination h'.deriv_left - h.deriv_left
    have e2 : lobDeriv β' - lobDeriv β = -(I * p / 2 * ((β' - α') - (β - α))) := by
      linear_combination h'.deriv_right - h.deriv_right
    rw [← add_re, e1, e2]
    have : I * p / 2 * ((β' - α') - (β - α)) * conj (α' - α) +
        -(I * p / 2 * ((β' - α') - (β - α))) * conj (β' - β) =
        -(I * p / 2) * ((β' - α' - (β - α)) * conj (β' - α' - (β - α))) := by
      simp only [map_sub]; ring
    rw [this, mul_conj]
    simp
  have hα := re_lobDeriv_sub_mul_conj_nonpos h.re_mem_left h'.re_mem_left
  have hβ := re_lobDeriv_sub_mul_conj_nonpos h.re_mem_right h'.re_mem_right
  constructor <;> by_contra hne
  · linarith [re_lobDeriv_sub_mul_conj_neg h.re_mem_left h'.re_mem_left (Ne.symm hne)]
  · linarith [re_lobDeriv_sub_mul_conj_neg h.re_mem_right h'.re_mem_right (Ne.symm hne)]

/-- The mirror image of a saddle. -/
theorem mirror (h : IsSaddle p α β) :
    IsSaddle (-p) (starRingEnd ℂ β) (starRingEnd ℂ α) := by
  have hpi := Real.pi_pos
  obtain ⟨ha, hb⟩ := And.intro h.re_mem_left h.re_mem_right
  refine ⟨by simpa using hb, by simpa using ha, ?_, ?_⟩
  · have := congrArg (starRingEnd ℂ) h.deriv_right
    simp [map_ofNat] at this
    rw [lobDeriv_conj hb.1 (by linarith [hb.2])]
    push_cast
    linear_combination this
  · have := congrArg (starRingEnd ℂ) h.deriv_left
    simp [map_ofNat] at this
    rw [lobDeriv_conj ha.1 (by linarith [ha.2])]
    push_cast
    linear_combination this

/-- At a saddle the two derivatives of `lob` are opposite. -/
theorem lobDeriv_add (h : IsSaddle p α β) : lobDeriv α + lobDeriv β = 0 := by
  linear_combination h.deriv_left + h.deriv_right

/-- The imaginary parts of the equations: the rate of the linear phase. -/
theorem im_lobDeriv (h : IsSaddle p α β) :
    (lobDeriv α).im = π + p * (β.re - α.re) / 2 ∧
      (lobDeriv β).im = -(π + p * (β.re - α.re) / 2) := by
  have e1 := congrArg Complex.im h.deriv_left
  have e2 := congrArg Complex.im h.deriv_right
  simp [mul_im, mul_re] at e1 e2
  exact ⟨by linarith, by linarith⟩

/-- The real part of the equation: the distance of the imaginary parts. -/
theorem re_lobDeriv (h : IsSaddle p α β) :
    (lobDeriv α).re = -(p * (β.im - α.im) / 2) := by
  have e1 := congrArg Complex.re h.deriv_left
  simp [mul_im, mul_re] at e1
  linarith

/-- At a saddle `4 sin α sin β = 1`. -/
theorem two_sin_mul_two_sin (h : IsSaddle p α β) : 2 * sin α * (2 * sin β) = 1 := by
  have hpi := Real.pi_pos
  have ha := h.re_mem_left
  have hb := h.re_mem_right
  have hsum := h.lobDeriv_add
  rw [lobDeriv_eq ha.1 (by linarith [ha.2]),
    lobDeriv_eq hb.1 (by linarith [hb.2])] at hsum
  have hne : ∀ w : ℂ, 0 < w.re → w.re < π → 2 * sin w ≠ 0 := fun w h0 h1 hw => by
    have := re_sin_pos h0 h1
    simp [(mul_eq_zero.1 hw).resolve_left two_ne_zero] at this
  have he : log (2 * sin β) = -log (2 * sin α) := by linear_combination -hsum / 2
  rw [← exp_log (hne β hb.1 (by linarith [hb.2])), he, exp_neg,
    exp_log (hne α ha.1 (by linarith [ha.2])),
    mul_inv_cancel₀ (hne α ha.1 (by linarith [ha.2]))]

end IsSaddle

/-- The imaginary part of the derivative of `lob` has the sign opposite to the height. -/
theorem im_lobDeriv_pos_iff (h0 : 0 < α.re) (h1 : α.re < π / 2) :
    0 < (lobDeriv α).im ↔ α.im < 0 := by
  rw [lobDeriv_eq h0 (by linarith [Real.pi_pos])]
  have h : (2 * sin α).im = 2 * (Real.cos α.re * Real.sinh α.im) := by
    have e := im_sin_add_mul_I α.re α.im
    rw [re_add_im] at e
    simp [e]
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  calc 0 < (-2 * log (2 * sin α)).im ↔ arg (2 * sin α) < 0 := by
        simp only [neg_mul, neg_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, log_im]
        constructor <;> intro <;> linarith
    _ ↔ α.im < 0 := by
        rw [arg_neg_iff, h]
        exact ⟨fun h' => Real.sinh_neg_iff.1 (by nlinarith),
          fun h' => by nlinarith [Real.sinh_neg_iff.2 h']⟩

/-- The real part of the derivative of `lob`. -/
theorem re_lobDeriv_eq (h0 : 0 < α.re) (h1 : α.re < π) :
    (lobDeriv α).re = -Real.log (4 * (Real.sin α.re ^ 2 + Real.sinh α.im ^ 2)) := by
  rw [lobDeriv_eq h0 h1]
  have hn : ‖2 * sin α‖ ^ 2 = 4 * (Real.sin α.re ^ 2 + Real.sinh α.im ^ 2) := by
    rw [norm_mul, mul_pow, ← normSq_eq_norm_sq (sin α), ← normSq_sin_add_mul_I, re_add_im]
    norm_num
  simp [mul_re, log_re, ← hn, Real.log_pow]

/-- For a positive slope the rate of the linear phase is positive, so the first coordinate of a
saddle lies below the real axis and the second above. -/
theorem IsSaddle.im_signs (h : IsSaddle p α β) (hp : 5 ≤ p) :
    0 < π + p * (β.re - α.re) / 2 ∧ α.im < 0 ∧ 0 < β.im := by
  have hpi := Real.pi_pos
  obtain ⟨ha, hb⟩ := And.intro h.re_mem_left h.re_mem_right
  obtain ⟨hA, hB⟩ := h.im_lobDeriv
  have hc : 0 < π + p * (β.re - α.re) / 2 := by
    by_contra hc
    push Not at hc
    have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hy : 0 ≤ α.im := not_lt.1 fun h' => by
      linarith [(im_lobDeriv_pos_iff ha.1 ha.2).2 h']
    have ht : β.im ≤ 0 := by
      have hs := (im_lobDeriv_pos_iff (α := conj β) (by simpa using hb.1) (by simpa using hb.2))
      rw [lobDeriv_conj hb.1 (by linarith [hb.2]), conj_im, conj_im, neg_neg_iff_pos] at hs
      by_contra h'
      push Not at h'
      linarith [hs.2 h']
    have hab : β.re < α.re := by nlinarith
    -- moduli
    have hre := h.re_lobDeriv
    have hreA := re_lobDeriv_eq ha.1 (by linarith [ha.2] : α.re < π)
    have hreB := re_lobDeriv_eq hb.1 (by linarith [hb.2] : β.re < π)
    have hsum : (lobDeriv α).re + (lobDeriv β).re = 0 := by
      rw [← add_re, h.lobDeriv_add, zero_re]
    have h0 : p * (β.im - α.im) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hsa := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2])
    have hsb := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2])
    have hA1 : 4 * (Real.sin α.re ^ 2 + Real.sinh α.im ^ 2) ≤ 1 :=
      (Real.log_nonpos_iff (by positivity)).1 (by linarith)
    have hB1 : 1 ≤ 4 * (Real.sin β.re ^ 2 + Real.sinh β.im ^ 2) :=
      (Real.log_nonneg_iff (by positivity)).1 (by linarith)
    have hsin : Real.sin β.re < Real.sin α.re :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hb.1]) ha.2.le hab
    have hlt : α.im < -β.im := Real.sinh_lt_sinh.1 (by
      rw [Real.sinh_neg]
      nlinarith [Real.sinh_nonneg_iff.2 hy, Real.sinh_nonpos_iff.2 ht, mul_lt_mul'' hsin hsin
        hsb.le hsb.le])
    -- the imaginary part of the product of the sines
    have him := congrArg Complex.im h.two_sin_mul_two_sin
    have a1 := re_sin_add_mul_I α.re α.im
    have a2 := im_sin_add_mul_I α.re α.im
    have b1 := re_sin_add_mul_I β.re β.im
    have b2 := im_sin_add_mul_I β.re β.im
    rw [re_add_im] at a1 a2 b1 b2
    simp [mul_im, mul_re, a1, a2, b1, b2] at him
    have hd : 0 < Real.sin α.re * Real.cos β.re - Real.cos α.re * Real.sin β.re := by
      rw [← Real.sin_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.2, hb.1])
    have hh : Real.sinh α.im * Real.cosh β.im + Real.cosh α.im * Real.sinh β.im < 0 := by
      rw [← Real.sinh_add, Real.sinh_neg_iff]
      linarith
    have hP : 0 ≤ Real.cos α.re * Real.sin β.re :=
      mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1], ha.2.le⟩) hsb.le
    have hQ : 0 ≤ Real.sinh α.im * Real.cosh β.im :=
      mul_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos _).le
    nlinarith [mul_nonneg hP (neg_nonneg.2 hh.le),
      mul_pos hd (show 0 < -(Real.cosh α.im * Real.sinh β.im) by linarith)]
  refine ⟨hc, (im_lobDeriv_pos_iff ha.1 ha.2).1 (by linarith), ?_⟩
  have hs := (im_lobDeriv_pos_iff (α := conj β) (by simpa using hb.1) (by simpa using hb.2))
  rw [lobDeriv_conj hb.1 (by linarith [hb.2]), conj_im, conj_im, neg_neg_iff_pos] at hs
  exact hs.1 (by linarith)

/-- The derivative of the real part of the potential along a line over the square. -/
theorem hasDerivAt_re_potential_line (p : ℤ) (a b u w : ℂ) {s : ℝ}
    (ha : (a + s * u).re ∈ Set.Ioo 0 (π / 2)) (hb : (b + s * w).re ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (fun s : ℝ => (potential p (a + s * u) (b + s * w)).re)
      ((lobDeriv (a + s * u) - π * I - I * p * (b + s * w - (a + s * u)) / 2) * u +
        (lobDeriv (b + s * w) + π * I + I * p * (b + s * w - (a + s * u)) / 2) * w).re s := by
  have hl : ∀ c e : ℂ, HasDerivAt (fun z : ℂ => c + z * e) e s := fun c e => by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const e).const_add c
  have hd := (hl b w).sub (hl a u)
  have h1 := (hasDerivAt_lob ha.1 (by linarith [ha.2, Real.pi_pos])).comp
    (h := fun z : ℂ => a + z * u) (s : ℂ) (hl a u)
  have h2 := (hasDerivAt_lob hb.1 (by linarith [hb.2, Real.pi_pos])).comp
    (h := fun z : ℂ => b + z * w) (s : ℂ) (hl b w)
  refine HasDerivAt.real_of_complex (e := fun z : ℂ => potential p (a + z * u) (b + z * w)) ?_
  refine (((h1.add h2).add (hd.const_mul (π * I))).add
    (((hd.pow 2).const_mul (I * p)).div_const 4)).congr_deriv ?_
  simp
  ring

/-- The saddle is the strict top of the horizontal section through it. -/
theorem IsSaddle.re_potential_lt_of_ne (h : IsSaddle p α β) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 (π / 2)) (hb : b ∈ Set.Ioo 0 (π / 2))
    (hne : (a, b) ≠ (α.re, β.re)) :
    (potential p (a + α.im * I) (b + β.im * I)).re < (potential p α β).re := by
  set u : ℝ := a - α.re with hu
  set w : ℝ := b - β.re with hw
  set g : ℝ → ℝ := fun s => (potential p (α + s * u) (β + s * w)).re
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (α + (s : ℂ) * u).re ∈ Set.Ioo 0 (π / 2) ∧
      (β + (s : ℂ) * w).re ∈ Set.Ioo 0 (π / 2) := fun s hs => by
    exact ⟨by simpa [hu] using (convex_Ioo 0 (π / 2)).add_smul_sub_mem h.re_mem_left ha hs,
      by simpa [hw] using (convex_Ioo 0 (π / 2)).add_smul_sub_mem h.re_mem_right hb hs⟩
  have hd := fun s hs => hasDerivAt_re_potential_line p α β u w (hmem s hs).1 (hmem s hs).2
  have hanti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    obtain ⟨hsα, hsβ⟩ := hmem s (Set.Ioo_subset_Icc_self hs)
    rw [(hd s (Set.Ioo_subset_Icc_self hs)).deriv]
    have hα := re_lobDeriv_sub_mul_conj_nonpos h.re_mem_left hsα
    have hβ := re_lobDeriv_sub_mul_conj_nonpos h.re_mem_right hsβ
    have hor : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (Prod.ext (sub_eq_zero.1 hn.1) (sub_eq_zero.1 hn.2))
    have hneg : ((lobDeriv (α + s * u) - lobDeriv α) * conj (α + s * u - α)).re +
        ((lobDeriv (β + s * w) - lobDeriv β) * conj (β + s * w - β)).re < 0 := by
      rcases hor with hor | hor
      · linarith [re_lobDeriv_sub_mul_conj_neg h.re_mem_left hsα
          fun e => hor (by simpa [hs.1.ne'] using e.symm)]
      · linarith [re_lobDeriv_sub_mul_conj_neg h.re_mem_right hsβ
          fun e => hor (by simpa [hs.1.ne'] using e.symm)]
    have e1 := congrArg Complex.re h.deriv_left
    have e2 := congrArg Complex.re h.deriv_right
    simp [mul_re, mul_im] at hneg e1 e2 ⊢
    nlinarith [hs.1, mul_eq_zero_of_left e1 (s * u), mul_eq_zero_of_left e2 (s * w)]
  have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) one_pos
  simp only [g, ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul] at this
  rwa [show α + (u : ℂ) = (a : ℂ) + α.im * I by apply Complex.ext <;> simp [hu],
    show β + (w : ℂ) = (b : ℂ) + β.im * I by apply Complex.ext <;> simp [hw]] at this

/-- Over the line where the linear phase vanishes the real point is the strict bottom of its
vertical section. -/
theorem re_potential_lt_vertical {a b y t : ℝ} (ha : a ∈ Set.Ioo 0 (π / 2))
    (hb : b ∈ Set.Ioo 0 (π / 2)) (hline : π + p * (b - a) / 2 = 0) (hne : y ≠ 0 ∨ t ≠ 0) :
    (potential p a b).re < (potential p (a + y * I) (b + t * I)).re := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun s => (potential p (a + s * (y * I)) (b + s * (t * I))).re
  have hmem : ∀ s : ℝ, ((a : ℂ) + s * (y * I)).re ∈ Set.Ioo 0 (π / 2) ∧
      ((b : ℂ) + s * (t * I)).re ∈ Set.Ioo 0 (π / 2) := fun s => by simp [ha.1, ha.2, hb.1, hb.2]
  have hd := fun s : ℝ =>
    hasDerivAt_re_potential_line p a b (y * I) (t * I) (hmem s).1 (hmem s).2
  have hmono : StrictMonoOn g (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have ha' : (a : ℂ).re ∈ Set.Ioo 0 (π / 2) := by simpa using ha
    have hb' : (b : ℂ).re ∈ Set.Ioo 0 (π / 2) := by simpa using hb
    have hneg : ((lobDeriv (a + s * (y * I)) - lobDeriv a) * conj (a + s * (y * I) - a)).re +
        ((lobDeriv (b + s * (t * I)) - lobDeriv b) * conj (b + s * (t * I) - b)).re < 0 := by
      rcases hne with h | h
      · linarith [re_lobDeriv_sub_mul_conj_nonpos hb' (hmem s).2,
          re_lobDeriv_sub_mul_conj_neg ha' (hmem s).1
            fun e => h (by simpa [hs.1.ne', I_ne_zero] using e.symm)]
      · linarith [re_lobDeriv_sub_mul_conj_nonpos ha' (hmem s).1,
          re_lobDeriv_sub_mul_conj_neg hb' (hmem s).2
            fun e => h (by simpa [hs.1.ne', I_ne_zero] using e.symm)]
    have e1 := lobDeriv_im_eq_zero ha.1 (by linarith [ha.2] : a < π)
    have e2 := lobDeriv_im_eq_zero hb.1 (by linarith [hb.2] : b < π)
    simp [mul_re, mul_im] at hneg e1 e2 ⊢
    nlinarith [hs.1, mul_eq_zero_of_left e1 (s * y), mul_eq_zero_of_left e2 (s * t),
      mul_eq_zero_of_left hline (s * y), mul_eq_zero_of_left hline (s * t)]
  have := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) one_pos
  simpa [g] using this

/-- The critical value exceeds the real rate on the line where the linear phase vanishes. -/
theorem IsSaddle.re_lob_add_lt (h : IsSaddle p α β) (hp : 5 ≤ p) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 (π / 2)) (hb : b ∈ Set.Ioo 0 (π / 2))
    (hline : π + p * (b - a) / 2 = 0) :
    2 * Hyperbolic.lobachevsky a + 2 * Hyperbolic.lobachevsky b < (potential p α β).re := by
  obtain ⟨hc, hy, -⟩ := h.im_signs hp
  have hne : (a, b) ≠ (α.re, β.re) := fun e => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact hc.ne' hline
  have hpot : (potential p a b).re = (lob a).re + (lob b).re := by simp [potential, pow_two]
  have h1 := re_potential_lt_vertical ha hb hline (y := α.im) (t := β.im) (Or.inl hy.ne)
  have h2 := h.re_potential_lt_of_ne ha hb hne
  rw [hpot, re_lob_ofReal ha.1 (by linarith [ha.2, Real.pi_pos]),
    re_lob_ofReal hb.1 (by linarith [hb.2, Real.pi_pos])] at h1
  linarith

section shapes

open Canon.UpperHalfSpace3.FigureEight.Surgery

/-- The coordinate of a shape `z` of the upper half plane: `1 - 1 / z = exp (2iα)`. -/
def shapeCoordinate (z : ℂ) : ℂ := -I / 2 * (log (z - 1) - log z)

/-- The shape belonging to the coordinate of a shape is that shape. -/
theorem inv_one_sub_exp_shapeCoordinate (hz : 0 < z.im) :
    (1 - cexp (2 * I * shapeCoordinate z))⁻¹ = z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : z - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hz
  have e : 2 * I * shapeCoordinate z = log (z - 1) - log z := by
    rw [shapeCoordinate]
    linear_combination -(log (z - 1) - log z) * I_sq
  rw [e, exp_sub, exp_log h1, exp_log h0, one_sub_div h0, sub_sub_cancel, inv_div, div_one]

/-- The coordinate of a shape lies over `(0, π/2)`, and there the derivative of `lob` is
`log z + log (z - 1) - π i`. -/
theorem shapeCoordinate_spec (hz : 0 < z.im) :
    (shapeCoordinate z).re ∈ Set.Ioo 0 (π / 2) ∧
      lobDeriv (shapeCoordinate z) = log z + log (z - 1) - π * I := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : z - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hz
  have hq : 0 < ((z - 1) / z).im := by
    rw [sub_div, div_self h0]
    simp [inv_im, neg_div, div_pos hz (normSq_pos.2 h0)]
  have ha : ∀ w : ℂ, 0 < w.im → 0 < arg w ∧ arg w < π := fun w hw =>
    ⟨(arg_nonneg_iff.2 hw.le).lt_of_ne fun h => by simp [(arg_eq_zero_iff.1 h.symm).2] at hw,
      (arg_le_pi w).lt_of_ne fun h => by simp [(arg_eq_pi_iff.1 h).2] at hw⟩
  obtain ⟨a0, a1⟩ := ha z hz
  obtain ⟨b0, b1⟩ := ha (z - 1) (by simpa using hz)
  obtain ⟨q0, q1⟩ := ha _ hq
  have hlog : log ((z - 1) / z) = log (z - 1) - log z := by
    have e : (z - 1) / z = cexp (log (z - 1) - log z) := by
      rw [exp_sub, exp_log h1, exp_log h0]
    rw [e, log_exp (by simp [log_im]; linarith) (by simp [log_im]; linarith)]
  have harg := congrArg Complex.im hlog
  simp [log_im] at harg
  refine ⟨?_, ?_⟩
  · simp [shapeCoordinate, mul_re, log_im]
    constructor <;> linarith
  · have he : cexp (2 * I * shapeCoordinate z) = (z - 1) / z := by
      rw [shapeCoordinate, ← mul_assoc, show 2 * I * (-I / 2) = 1 by linear_combination -I_sq,
        one_mul, ← hlog, exp_log (div_ne_zero h1 h0)]
    rw [lobDeriv, he, one_sub_div h0, sub_sub_cancel, one_div,
      log_inv _ (ne_of_lt a1), shapeCoordinate]
    linear_combination -(log (z - 1) - log z) * I_sq

/-- On the strip the logarithms of a shape give back the parameter. -/
theorem log_shape_add {v : ℂ} (hv : v ∈ strip) :
    log (shape v) + log (shape v - 1) - π * I = v := by
  have hz := shape_im_pos hv
  have h0 : shape v ≠ 0 := fun h => by simp [h] at hz
  have h1 : shape v - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hz
  obtain ⟨hs, hl⟩ := shapeCoordinate_spec hz
  have hL := abs_lt.1 (abs_im_lobDeriv_lt hs.1 (by linarith [hs.2, Real.pi_pos]))
  rw [hl] at hL
  obtain ⟨v1, v2⟩ := abs_lt.1 hv.1
  have e : cexp (log (shape v) + log (shape v - 1) - π * I) = cexp v := by
    rw [exp_sub, exp_add, exp_log h0, exp_log h1, exp_pi_mul_I, shape_mul_sub_one]
    ring
  rw [← log_exp hL.1 hL.2.le, e, log_exp v1 v2.le]

/-- **The saddle from the shapes.** A solution of the filled gluing equation in the strip gives a
saddle, with `z = 1 / (1 - exp (2iα))`, `w = 1 / (1 - exp (2iβ))` the two shapes, `lobDeriv α` the
parameter and `i (α - β)` the meridian. -/
theorem isSaddle_shapeCoordinate {v : ℂ} (hv : v ∈ strip)
    (h : (p : ℂ) * meridian v + 2 * v = 2 * π * I) :
    IsSaddle p (shapeCoordinate (shape v)) (shapeCoordinate (shape (-v))) ∧
      lobDeriv (shapeCoordinate (shape v)) = v ∧
      I * (shapeCoordinate (shape v) - shapeCoordinate (shape (-v))) = meridian v := by
  obtain ⟨ha, la⟩ := shapeCoordinate_spec (shape_im_pos hv)
  obtain ⟨hb, lb⟩ := shapeCoordinate_spec (shape_im_pos (neg_mem_strip hv))
  have va := log_shape_add hv
  have vb := log_shape_add (neg_mem_strip hv)
  rw [va] at la
  rw [vb] at lb
  have hm : I * (shapeCoordinate (shape v) - shapeCoordinate (shape (-v))) = meridian v := by
    rw [meridian, shapeCoordinate, shapeCoordinate]
    linear_combination (-(1 / 2 : ℂ)) * va - (1 / 2 : ℂ) * vb -
      (log (shape v - 1) - log (shape v) - log (shape (-v) - 1) + log (shape (-v))) / 2 * I_sq
  refine ⟨⟨ha, hb, ?_, ?_⟩, la, hm⟩
  · rw [la]
    linear_combination (1 / 2 : ℂ) * h + (p : ℂ) / 2 * hm
  · rw [lb]
    linear_combination (-(1 / 2 : ℂ)) * h - (p : ℂ) / 2 * hm

/-- **Existence of the saddle** for `5 ≤ |p|`, with the parameter of the filled gluing equation:
the shapes are `1 / (1 - exp (2iα))` and `1 / (1 - exp (2iβ))`. -/
theorem exists_isSaddle (hp : 5 ≤ |p|) :
    ∃ α β, IsSaddle p α β ∧ ∃ v ∈ strip, (p : ℂ) * meridian v + 2 * v = 2 * π * I ∧
      lobDeriv α = v ∧ I * (α - β) = meridian v ∧ (1 - cexp (2 * I * α))⁻¹ = shape v ∧
      (1 - cexp (2 * I * β))⁻¹ = shape (-v) := by
  obtain ⟨v, hv, h⟩ := exists_mem_strip (p := p) (q := 1) one_ne_zero
    (by rw [abs_one]; omega) fun _ => hp
  rw [Int.cast_one, mul_one] at h
  obtain ⟨hs, hl, hm⟩ := isSaddle_shapeCoordinate hv h
  exact ⟨_, _, hs, v, hv, h, hl, hm, inv_one_sub_exp_shapeCoordinate (shape_im_pos hv),
    inv_one_sub_exp_shapeCoordinate (shape_im_pos (neg_mem_strip hv))⟩

/-- Every saddle of a slope with `5 ≤ |p|` comes from the filled gluing equation. -/
theorem IsSaddle.exists_mem_strip (h : IsSaddle p α β) (hp : 5 ≤ |p|) :
    ∃ v ∈ strip, (p : ℂ) * meridian v + 2 * v = 2 * π * I ∧ lobDeriv α = v ∧
      I * (α - β) = meridian v ∧ (1 - cexp (2 * I * α))⁻¹ = shape v ∧
      (1 - cexp (2 * I * β))⁻¹ = shape (-v) := by
  obtain ⟨a, b, hab, hv⟩ := exists_isSaddle hp
  obtain ⟨rfl, rfl⟩ := h.unique hab
  exact hv

end shapes

end WRT.FigureEightAsymptotics

end
