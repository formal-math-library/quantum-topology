import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeBound
import Mathlib.Topology.Sion

/-!
# The saddle of a double twist knot

The potential of the double twist knot `J(k, l)` is the sum of the rates of two octahedra and of a
quadratic form with imaginary coefficients.  So its real part is concave in the real parts and
convex in the imaginary parts of the two variables, and Sion's minimax theorem gives a saddle over
the closed square.  If the value is larger than that of one octahedron, the saddle lies in the
interior, where it is a critical point.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.rateLevel`: the real part of the inner rate.
* `KashaevVolumeConjecture.DoubleTwist.bandLevel`: the real part of the potential.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_saddle`: existence of the saddle.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.im_add_neg`,
  `KashaevVolumeConjecture.DoubleTwist.IsCritical.re_innerSlope_lt`: it lies below the real axis.
-/

noncomputable section

open Complex Set KashaevVolumeConjecture.TwistKnots
open WRT.FigureEightAsymptotics (lobDeriv height)
open scoped Real ComplexConjugate

namespace KashaevVolumeConjecture.DoubleTwist

variable {k l x t : ℝ}

/-- The real part of the inner rate at `x + i t`, extended to the closed strip. -/
def rateLevel (x t : ℝ) : ℝ := level 0 x t - 2 * π * t

/-- The level is even in the real part. -/
theorem rateLevel_neg_left (x t : ℝ) : rateLevel (-x) t = rateLevel x t := by
  simp only [rateLevel, level, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The level is strictly concave in the real part. -/
theorem strictConcaveOn_rateLevel (t : ℝ) :
    StrictConcaveOn ℝ (Icc (-(1 / 2)) (1 / 2)) fun x => rateLevel x t := by
  refine ⟨convex_Icc _ _, fun a ha b hb hab μ ν hμ hν hμν => ?_⟩
  have h := (strictConcaveOn_level 0 t).2 ha hb hab hμ hν hμν
  simp only [rateLevel, smul_eq_mul] at h ⊢
  have e : 2 * π * t = μ * (2 * π * t) + ν * (2 * π * t) := by
    rw [← add_mul, hμν, one_mul]
  linarith

/-- The level is convex in the imaginary part. -/
theorem convexOn_rateLevel (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ConvexOn ℝ univ (rateLevel x) := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  have h := (convexOn_level 0 hx).2 (mem_univ a) (mem_univ b) hμ hν hμν
  simp only [rateLevel, smul_eq_mul] at h ⊢
  linarith

/-- At the ends the level is `π |t| / 2`. -/
theorem rateLevel_half (t : ℝ) : rateLevel (1 / 2) t = π * |t| / 2 := by
  rw [rateLevel, level_half]
  ring

/-- The level is at least its value at the ends. -/
theorem le_rateLevel (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    π * |t| / 2 ≤ rateLevel x t := by
  have h := (strictConcaveOn_rateLevel t).concaveOn.min_le_of_mem_Icc
    (x := -(1 / 2)) (y := 1 / 2) (by norm_num) (by norm_num) hx
  rwa [rateLevel_neg_left, min_self, rateLevel_half] at h

/-- On the real line the level is largest in the middle. -/
theorem rateLevel_le (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    rateLevel x t ≤ rateLevel 0 t := by
  have h := (strictConcaveOn_rateLevel t).concaveOn.2 hx
    (show -x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, rateLevel_neg_left] at h
  rw [show 1 / 2 * x + 1 / 2 * -x = 0 by ring] at h
  linarith

/-- The level is the real part of the inner rate. -/
theorem re_innerRate {z : ℂ} (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (innerRate z).re = rateLevel z.re z.im := by
  rw [rateLevel, ← re_potential hz, potential]
  simp

/-- The partial derivatives of the level. -/
theorem hasDerivAt_rateLevel (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    HasDerivAt (fun x => rateLevel x t) (innerSlope (x + t * I)).re x ∧
      HasDerivAt (rateLevel x) (-(innerSlope (x + t * I)).im) t := by
  have hre : ((x : ℂ) + t * I).re = x := by simp
  have h := hasDerivAt_potential (B := 0) (u := x + t * I) (by rwa [hre])
  have e : potentialDeriv 0 (x + t * I) = innerSlope (x + t * I) - 2 * π * I := by
    rw [innerSlope_eq_potentialDeriv, add_sub_cancel_right]
  have hlev : ∀ {y s : ℝ}, y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      rateLevel y s = (potential 0 (y + s * I)).re - 2 * π * s := fun {y s} hy => by
    rw [re_potential (by simpa using hy), rateLevel]
    simp
  constructor
  · have h1 : HasDerivAt (fun z : ℂ => potential 0 (z + t * I)) _ (x : ℂ) := h.comp_add_const _ _
    refine ((h1.real_of_complex.sub_const (2 * π * t)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hlev hy
    · simp [e]
  · have h1 : HasDerivAt (fun z : ℂ => potential 0 (x + z * I))
        (potentialDeriv 0 (x + t * I) * I) (t : ℂ) :=
      h.comp (h := fun z : ℂ => (x : ℂ) + z * I) (t : ℂ)
        (by simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ))
    refine ((h1.real_of_complex.sub ((hasDerivAt_id t).const_mul (2 * π))).congr_of_eventuallyEq
      (.of_forall fun s => hlev hx)).congr_deriv ?_
    simp [e]

/-- The level is continuous on the closed strip. -/
theorem continuousOn_rateLevel :
    ContinuousOn (fun p : ℝ × ℝ => rateLevel p.1 p.2) (Icc (-(1 / 2)) (1 / 2) ×ˢ univ) := by
  have hπ := Real.pi_pos
  have h : ∀ s : ℝ, |s| ≤ 1 → ContinuousOn (fun p : ℝ × ℝ =>
      height (π / 4 + s * (π * p.1 / 2)) (π * p.2 / 2)) (Icc (-(1 / 2)) (1 / 2) ×ˢ univ) :=
    fun s hs => WRT.FigureEightAsymptotics.continuousOn_height.comp
      (f := fun p : ℝ × ℝ => (π / 4 + s * (π * p.1 / 2), π * p.2 / 2)) (by fun_prop)
      fun p hp => by
        have h1 : |s * (π * p.1 / 2)| ≤ π / 4 := by
          have h2 : |p.1| ≤ 1 / 2 := abs_le.2 hp.1
          have h3 : |π * p.1 / 2| ≤ π / 4 := by
            rw [abs_div, abs_mul, abs_of_pos hπ, abs_two]
            nlinarith
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h3
        rw [abs_le] at h1
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, mem_univ _⟩
  have h1 := h 1 (by simp)
  have h2 := h (-1) (by simp)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h1 h2
  exact ((((h1.add h2).div_const π).sub (by fun_prop)).add (by fun_prop)).sub (by fun_prop)

/-- The real part of the potential of two octahedra with the real parts `x` and the heights `t`. -/
def bandLevel (k l : ℝ) (t x : ℝ × ℝ) : ℝ :=
  rateLevel x.1 t.1 + rateLevel x.2 t.2 - π * ((k * (x.1 + x.2) / 2 - 1) * (t.1 + t.2) +
    (1 - (x.1 - x.2) / 2) / l * (t.1 - t.2))

/-- The real parts of two octahedra. -/
def angleSquare : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2)

/-- The square is convex. -/
theorem convex_angleSquare : Convex ℝ angleSquare := (convex_Icc _ _).prod (convex_Icc _ _)

/-- The level is concave in the real parts. -/
theorem concaveOn_bandLevel (k l : ℝ) (t : ℝ × ℝ) :
    ConcaveOn ℝ angleSquare (bandLevel k l t) := by
  refine ⟨convex_angleSquare, fun a ha b hb μ ν hμ hν hμν => ?_⟩
  have h1 := (strictConcaveOn_rateLevel t.1).concaveOn.2 ha.1 hb.1 hμ hν hμν
  have h2 := (strictConcaveOn_rateLevel t.2).concaveOn.2 ha.2 hb.2 hμ hν hμν
  simp only [bandLevel, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    at h1 h2 ⊢
  obtain rfl : ν = 1 - μ := by linarith
  refine le_trans (le_of_eq ?_) (sub_le_sub_right (add_le_add h1 h2) _)
  ring

/-- The level is convex in the heights. -/
theorem convexOn_bandLevel (k l : ℝ) {x : ℝ × ℝ} (hx : x ∈ angleSquare) :
    ConvexOn ℝ univ fun t => bandLevel k l t x := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  have h1 := (convexOn_rateLevel hx.1).2 (mem_univ a.1) (mem_univ b.1) hμ hν hμν
  have h2 := (convexOn_rateLevel hx.2).2 (mem_univ a.2) (mem_univ b.2) hμ hν hμν
  simp only [bandLevel, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    at h1 h2 ⊢
  obtain rfl : ν = 1 - μ := by linarith
  refine le_trans (sub_le_sub_right (add_le_add h1 h2) _) (le_of_eq ?_)
  ring

/-- The level is continuous in the real parts and in the heights. -/
theorem continuousOn_bandLevel (k l : ℝ) : ContinuousOn
    (fun p : (ℝ × ℝ) × ℝ × ℝ => bandLevel k l p.1 p.2) (univ ×ˢ angleSquare) := by
  have h1 := continuousOn_rateLevel.comp (f := fun p : (ℝ × ℝ) × ℝ × ℝ => (p.2.1, p.1.1))
    (s := univ ×ˢ angleSquare) (by fun_prop) fun p hp => ⟨hp.2.1, mem_univ _⟩
  have h2 := continuousOn_rateLevel.comp (f := fun p : (ℝ × ℝ) × ℝ × ℝ => (p.2.2, p.1.2))
    (s := univ ×ˢ angleSquare) (by fun_prop) fun p hp => ⟨hp.2.2, mem_univ _⟩
  exact (h1.add h2).sub (by fun_prop)

/-- Growth of the level in the heights. -/
theorem le_bandLevel {x : ℝ × ℝ} (hx : x ∈ angleSquare) (t : ℝ × ℝ) :
    π * (1 / 2 - |k * (x.1 + x.2) / 2 - 1| - |(1 - (x.1 - x.2) / 2) / l|) * (|t.1| + |t.2|) ≤
      bandLevel k l t x := by
  have hπ := Real.pi_pos
  have h1 := le_rateLevel hx.1 t.1
  have h2 := le_rateLevel hx.2 t.2
  have h3 : (k * (x.1 + x.2) / 2 - 1) * (t.1 + t.2) ≤
      |k * (x.1 + x.2) / 2 - 1| * (|t.1| + |t.2|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  have h4 : (1 - (x.1 - x.2) / 2) / l * (t.1 - t.2) ≤
      |(1 - (x.1 - x.2) / 2) / l| * (|t.1| + |t.2|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hπ.le
  rw [bandLevel]
  linarith

/-- **The minimax theorem** for the level of two octahedra: if its minimum over the heights is
larger than the value of one octahedron for some real parts, then there is a saddle, and it lies
over the open square. -/
theorem exists_saddlePoint {c : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ angleSquare)
    (hQ : |k * (x₀.1 + x₀.2) / 2 - 1| + |(1 - (x₀.1 - x₀.2) / 2) / l| < 1 / 2)
    (hc : rateLevel 0 0 < c) (hlow : ∀ t, c ≤ bandLevel k l t x₀) :
    ∃ t x : ℝ × ℝ, x.1 ∈ Ioo (-(1 / 2)) (1 / 2) ∧ x.2 ∈ Ioo (-(1 / 2)) (1 / 2) ∧
      c ≤ bandLevel k l t x ∧ (∀ y ∈ angleSquare, bandLevel k l t y ≤ bandLevel k l t x) ∧
      ∀ᶠ s in nhds t, bandLevel k l t x ≤ bandLevel k l s x := by
  have hπ := Real.pi_pos
  set δ := π * (1 / 2 - |k * (x₀.1 + x₀.2) / 2 - 1| - |(1 - (x₀.1 - x₀.2) / 2) / l|) with hδ
  have hδ0 : 0 < δ := mul_pos hπ (by linarith)
  have h00 : 0 ≤ rateLevel 0 0 := by simpa using le_rateLevel (x := 0) (by norm_num) 0
  set R := 2 * rateLevel 0 0 / δ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hcont := continuousOn_bandLevel k l
  obtain ⟨t, ht, x, hx, hsad⟩ := Sion.exists_isSaddlePointOn
    (X := Icc (-R) R ×ˢ Icc (-R) R) (Y := angleSquare) (f := bandLevel k l)
    ⟨(0, 0), ⟨by simp [hR0.le], by simp [hR0.le]⟩⟩ ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc)
    (fun x hx => (hcont.comp (f := fun t : ℝ × ℝ => (t, x)) (by fun_prop)
      fun t _ => ⟨mem_univ _, hx⟩).lowerSemicontinuousOn)
    (fun x hx => ((convexOn_bandLevel k l hx).subset (subset_univ _)
      ((convex_Icc _ _).prod (convex_Icc _ _))).quasiconvexOn)
    convex_angleSquare ⟨x₀, hx₀⟩ (isCompact_Icc.prod isCompact_Icc)
    (fun t _ => (hcont.comp (f := fun x : ℝ × ℝ => (t, x)) (by fun_prop)
      fun x hx => ⟨mem_univ _, hx⟩).upperSemicontinuousOn)
    (fun t _ => (concaveOn_bandLevel k l t).quasiconcaveOn)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-R) R ×ˢ Icc (-R) R := ⟨by simp [hR0.le], by simp [hR0.le]⟩
  have hV : c ≤ bandLevel k l t x := (hlow t).trans (hsad t ht x₀ hx₀)
  have hV0 : bandLevel k l t x ≤ rateLevel x.1 0 + rateLevel x.2 0 := by
    simpa [bandLevel] using hsad (0, 0) h0 x hx
  have hx1 := rateLevel_le hx.1 0
  have hx2 := rateLevel_le hx.2 0
  have hhalf : rateLevel (1 / 2) 0 = 0 := by
    rw [rateLevel_half]
    simp
  have hhalf' : rateLevel (-(1 / 2)) 0 = 0 := by rw [rateLevel_neg_left, hhalf]
  have hgrow := (le_bandLevel (k := k) (l := l) hx₀ t).trans (hsad t ht x₀ hx₀)
  rw [← hδ] at hgrow
  have hsum : |t.1| + |t.2| < R := by
    rw [hR, ← sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hδ0, mul_div_cancel₀ _ hδ0.ne']
    linarith
  refine ⟨t, x, ⟨hx.1.1.lt_of_ne ?_, hx.1.2.lt_of_ne ?_⟩, ⟨hx.2.1.lt_of_ne ?_, hx.2.2.lt_of_ne ?_⟩,
    hV, fun y hy => hsad t ht y hy, ?_⟩
  · intro h
    rw [← h, hhalf'] at hV0
    linarith
  · intro h
    rw [h, hhalf] at hV0
    linarith
  · intro h
    rw [← h, hhalf'] at hV0
    linarith
  · intro h
    rw [h, hhalf] at hV0
    linarith
  · have h1 := abs_lt.1 (show |t.1| < R by linarith [abs_nonneg t.2])
    have h2 := abs_lt.1 (show |t.2| < R by linarith [abs_nonneg t.1])
    filter_upwards [prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) (Icc_mem_nhds h2.1 h2.2)] with s hs
    exact hsad s hs x hx

/-- The value of an octahedron in terms of the level. -/
theorem shapeValue_eq {z : ℂ} (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    shapeValue z = π * (rateLevel z.re z.im + z.im * (innerSlope z).im) := by
  rw [shapeValue, blochWigner_add_blochWigner 0 hz, re_potential hz, rateLevel,
    innerSlope_eq_potentialDeriv]
  simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  ring

/-- A local extremum of a function plus a linear function. -/
theorem deriv_add_eq_zero {f g : ℝ → ℝ} {d a b y : ℝ} (hf : HasDerivAt f d y)
    (hg : ∀ s, g s = f s + (a * s + b)) (h : IsLocalExtr g y) : d + a = 0 := by
  refine h.hasDerivAt_eq_zero (((hf.add (((hasDerivAt_id y).const_mul a).add_const b)).congr_deriv
    (by simp)).congr_of_eventuallyEq (.of_forall hg))

/-- **Existence of the saddle** of the double twist knots. -/
theorem exists_saddle {c : ℝ} {x₀ : ℝ × ℝ} (hl : l ≠ 0) (hx₀ : x₀ ∈ angleSquare)
    (hQ : |k * (x₀.1 + x₀.2) / 2 - 1| + |(1 - (x₀.1 - x₀.2) / 2) / l| < 1 / 2)
    (hc : rateLevel 0 0 < c) (hlow : ∀ t, c ≤ bandLevel k l t x₀) :
    ∃ w₁ w₂, IsCritical k l 1 1 w₁ w₂ ∧ π * c ≤ shapeValue w₁ + shapeValue w₂ := by
  have hπ := Real.pi_pos
  obtain ⟨t, x, hx1, hx2, hV, hmax, hmin⟩ := exists_saddlePoint hx₀ hQ hc hlow
  obtain ⟨d1, e1⟩ := hasDerivAt_rateLevel hx1 t.1
  obtain ⟨d2, e2⟩ := hasDerivAt_rateLevel hx2 t.2
  have m1 := deriv_add_eq_zero (g := fun y => bandLevel k l t (y, x.2))
    (a := -π * (k / 2 * (t.1 + t.2) - 1 / (2 * l) * (t.1 - t.2)))
    (b := rateLevel x.2 t.2 - π * ((k * x.2 / 2 - 1) * (t.1 + t.2) +
      (1 + x.2 / 2) / l * (t.1 - t.2))) d1 (fun s => by rw [bandLevel]; field_simp; ring)
    (.inr (by
      filter_upwards [Icc_mem_nhds hx1.1 hx1.2] with y hy
      exact hmax (y, x.2) ⟨hy, Ioo_subset_Icc_self hx2⟩))
  have m2 := deriv_add_eq_zero (g := fun y => bandLevel k l t (x.1, y))
    (a := -π * (k / 2 * (t.1 + t.2) + 1 / (2 * l) * (t.1 - t.2)))
    (b := rateLevel x.1 t.1 - π * ((k * x.1 / 2 - 1) * (t.1 + t.2) +
      (1 - x.1 / 2) / l * (t.1 - t.2))) d2 (fun s => by rw [bandLevel]; field_simp; ring)
    (.inr (by
      filter_upwards [Icc_mem_nhds hx2.1 hx2.2] with y hy
      exact hmax (x.1, y) ⟨Ioo_subset_Icc_self hx1, hy⟩))
  have m3 := deriv_add_eq_zero (g := fun s => bandLevel k l (s, t.2) x)
    (a := -π * (k * (x.1 + x.2) / 2 - 1 + (1 - (x.1 - x.2) / 2) / l))
    (b := rateLevel x.2 t.2 - π * ((k * (x.1 + x.2) / 2 - 1) * t.2 -
      (1 - (x.1 - x.2) / 2) / l * t.2)) e1 (fun s => by rw [bandLevel]; ring)
    (.inl (by
      have h : Filter.Tendsto (fun s => (s, t.2)) (nhds t.1) (nhds t) :=
        (Continuous.prodMk_left t.2).tendsto t.1
      exact h.eventually hmin))
  have m4 := deriv_add_eq_zero (g := fun s => bandLevel k l (t.1, s) x)
    (a := -π * (k * (x.1 + x.2) / 2 - 1 - (1 - (x.1 - x.2) / 2) / l))
    (b := rateLevel x.1 t.1 - π * ((k * (x.1 + x.2) / 2 - 1) * t.1 +
      (1 - (x.1 - x.2) / 2) / l * t.1)) e2 (fun s => by rw [bandLevel]; ring)
    (.inl (by
      have h : Filter.Tendsto (fun s => (t.1, s)) (nhds t.2) (nhds t) :=
        (Continuous.prodMk_right t.1).tendsto t.2
      exact h.eventually hmin))
  have hl' : l * (1 / (2 * l)) = 1 / 2 := by field_simp
  have hl'' : l * ((1 - (x.1 - x.2) / 2) / l) = 1 - (x.1 - x.2) / 2 := mul_div_cancel₀ _ hl
  have hv₁ := shapeValue_eq (z := x.1 + t.1 * I) (by simpa using hx1)
  have hv₂ := shapeValue_eq (z := x.2 + t.2 * I) (by simpa using hx2)
  refine ⟨x.1 + t.1 * I, x.2 + t.2 * I, ⟨by simpa using hx1, by simpa using hx2, ?_, ?_⟩, ?_⟩
  · apply Complex.ext <;> simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, re_ofNat, im_ofNat, ofReal_one, one_re, one_im]
    · linear_combination m1 + m2
    · linear_combination -m3 - m4
  · apply Complex.ext <;> simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im,
      ofReal_re, ofReal_im, re_ofNat, im_ofNat, ofReal_one, one_re, one_im]
    · linear_combination l * (m2 - m1) + 2 * π * (t.1 - t.2) * hl'
    · linear_combination l * (m3 - m4) + 2 * π * hl''
  · rw [hv₁, hv₂, ← mul_add]
    refine mul_le_mul_of_nonneg_left (hV.trans_eq ?_) hπ.le
    simp only [bandLevel, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linear_combination t.1 * m3 + t.2 * m4

namespace IsCritical

variable {w₁ w₂ : ℂ}

/-- The saddle lies below the real axis in the colour of the first band. -/
theorem im_add_neg (h : IsCritical k l 1 1 w₁ w₂) : (w₁ + w₂).im < 0 := by
  have hπ := Real.pi_pos
  have h0 := h.add_eq
  rw [ofReal_one, mul_one] at h0
  have h1 := re_innerSlope_sub_mul_conj_neg h.re_mem_fst h.neg_swap.re_mem_fst fun e => by
    rw [e, innerSlope_neg] at h0
    exact two_pi_I_ne_zero (by linear_combination -h0)
  have h2 : (innerSlope w₁ - innerSlope (-w₂)) * conj (w₁ - -w₂) =
      (2 * π : ℝ) * (I * conj (w₁ + w₂)) - (π * k * normSq (w₁ + w₂) : ℝ) * I := by
    rw [innerSlope_neg, sub_neg_eq_add, sub_neg_eq_add]
    push_cast
    rw [← mul_conj]
    linear_combination conj (w₁ + w₂) * h0
  rw [h2, sub_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, sub_zero, I_mul_re, conj_im,
    neg_neg] at h1
  exact (pos_iff_neg_of_mul_neg h1).1 (by positivity)

/-- The saddle lies below the real axis in the colour of the second band. -/
theorem re_innerSlope_lt (h : IsCritical k l 1 1 w₁ w₂) :
    (innerSlope w₁).re < (innerSlope w₂).re := by
  have hπ := Real.pi_pos
  have h0 := h.sub_eq
  rw [ofReal_one, mul_one] at h0
  have h1 := re_innerSlope_sub_mul_conj_neg h.re_mem_fst h.re_mem_snd fun e => by
    rw [e, sub_self, sub_self, mul_zero, mul_zero, add_zero] at h0
    exact two_pi_I_ne_zero h0.symm
  have h2 := congrArg re h0
  have h3 := congrArg im h0
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, conj_re, conj_im] at h1 h2 h3
  have h4 := mul_neg_of_pos_of_neg hπ h1
  have h5 : π * (((innerSlope w₁).re - (innerSlope w₂).re) * (w₁.re - w₂.re) -
      ((innerSlope w₁).im - (innerSlope w₂).im) * -(w₁.im - w₂.im)) =
        2 * π * ((innerSlope w₁).re - (innerSlope w₂).re) := by
    linear_combination ((innerSlope w₁).re - (innerSlope w₂).re) * h3 -
      ((innerSlope w₁).im - (innerSlope w₂).im) * h2
  rw [h5] at h4
  exact sub_neg.1 ((pos_iff_neg_of_mul_neg h4).1 (by positivity))

end IsCritical

end KashaevVolumeConjecture.DoubleTwist
