import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.RangeCurve

/-!
# The curves over the chords behind the holes

The vertical plane over the abscissa half way between the centre of a hole and that of the next
one meets the disc with holes in a chord of the rim, so it cuts the standard surface in one closed
curve, which bounds the vertical disc over the chord. The holes up to that one are on one side of
the chord; for the first hole it is alone there.

## Main definitions

* `Canon.StandardSurface.chordAbscissa`: the abscissa behind the hole `i`;
* `Canon.StandardSurface.chordCurve`: the curve.

## Main results

* `Canon.StandardSurface.range_chordCurve`: it is the whole section of the surface by the plane.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i : ℕ}

/-- The abscissa half way between the centre of the hole `i` and that of the next one. -/
def chordAbscissa (i : ℕ) : ℝ := 9 / 2 + 3 * i

/-- Behind the first hole the abscissa is `9 / 2`. -/
@[simp] theorem chordAbscissa_zero : chordAbscissa 0 = 9 / 2 := by simp [chordAbscissa]

/-- The point of space of the curve over the chord behind the hole `i`. -/
def chordPoint (g i : ℕ) (t : ℝ) : Space :=
  !₂[chordAbscissa i, rim g (chordAbscissa i) * Real.cos (2 * Real.pi * t),
    rim g (chordAbscissa i) * Real.sin (2 * Real.pi * t) *
      √(collarRatio ((rim g (chordAbscissa i) * Real.sin (2 * Real.pi * t)) ^ 2))]

/-- The abscissae about a chord are inside the rim. -/
theorem rim_chordStrip (hi : i < g) {x : ℝ} (hx : |x - chordAbscissa i| ≤ 1 / 5) :
    0 < rim g x ∧ rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := by
  have h1 : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  obtain ⟨h2, h3⟩ := abs_le.1 hx
  rw [chordAbscissa] at h2 h3
  have h : 0 < (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := by nlinarith [i.cast_nonneg (α := ℝ)]
  exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩

/-- The half length of the chord. -/
theorem rim_chord (hi : i < g) :
    0 < rim g (chordAbscissa i) ∧
      rim g (chordAbscissa i) ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - chordAbscissa i ^ 2 :=
  rim_chordStrip hi (by simp)

/-- Over the abscissae about a chord only the rim bends the profile. -/
theorem profile_chordStrip (g : ℕ) {q : Space} (hq : |q 0 - chordAbscissa i| ≤ 1 / 5) :
    profile g q = collarRatio ((3 * (g : ℝ) + 2) ^ 2 - (q 0 ^ 2 + q 1 ^ 2)) *
      ((3 * (g : ℝ) + 2) ^ 2 - (q 0 ^ 2 + q 1 ^ 2)) := by
  obtain ⟨h2, h3⟩ := abs_le.1 hq
  rw [chordAbscissa] at h2 h3
  have hfar : ∀ l : Fin g, bump (1 - 2 * factor g (some l) q) = 0 := fun l => by
    refine bump_of_nonpos ?_
    have h1 : (3 / 2 : ℝ) ≤ (q 0 - 3 * ((l : ℕ) + 1)) ^ 2 := by
      rcases le_or_gt (l : ℕ) i with h | h
      · have : ((l : ℕ) : ℝ) ≤ i := by exact_mod_cast h
        nlinarith
      · have : (i : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
        nlinarith
    simp only [factor]
    nlinarith [sq_nonneg (q 1)]
  rw [profile, Fintype.sum_option, Finset.sum_eq_zero (fun l _ => hfar l), add_zero,
    collarRatio_spec.2.2]
  simp [factor]

/-- Over the chord only the rim bends the profile. -/
theorem profile_chord (g : ℕ) {q : Space} (hq : q 0 = chordAbscissa i) :
    profile g q = collarRatio ((3 * (g : ℝ) + 2) ^ 2 - (chordAbscissa i ^ 2 + q 1 ^ 2)) *
      ((3 * (g : ℝ) + 2) ^ 2 - (chordAbscissa i ^ 2 + q 1 ^ 2)) := by
  rw [profile_chordStrip (i := i) g (by simp [hq]), hq]

/-- The point of space is smooth. -/
theorem contDiff_chordPoint (g i : ℕ) : ContDiff ℝ ∞ (chordPoint g i) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [chordPoint] using contDiff_const
  · simp [chordPoint]
    fun_prop
  · simp [chordPoint]
    refine ContDiff.mul (by fun_prop) (contDiff_iff_contDiffAt.2 fun t => ContDiffAt.sqrt ?_ ?_)
    · exact (collarRatio_spec.1.comp (by fun_prop)).contDiffAt
    · exact (collarRatio_spec.2.1 _).ne'

/-- There is a simple closed curve through these points. -/
theorem exists_chordCurve (hi : i < g) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), ∀ t, incl (γ t) = chordPoint g i t := by
  obtain ⟨hR, hR2⟩ := rim_chord hi
  refine exists_simpleClosedCurve_of_incl (contDiff_chordPoint g i) (fun t => ?_) (fun t => ?_)
    (fun s t e => ?_) fun t ht => ?_
  · rw [rounded, profile_chord (i := i) g (by simp [chordPoint])]
    have : (3 * (g : ℝ) + 2) ^ 2 -
        (chordAbscissa i ^ 2 + (rim g (chordAbscissa i) * Real.cos (2 * Real.pi * t)) ^ 2) =
        (rim g (chordAbscissa i) * Real.sin (2 * Real.pi * t)) ^ 2 := by
      linear_combination -hR2 - rim g (chordAbscissa i) ^ 2 *
        Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [chordPoint, this]
    rw [mul_pow _ (√_), Real.sq_sqrt (collarRatio_spec.2.1 _).le]
    ring
  · simp [chordPoint, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hc := congrArg (· 1) e
    have hs := congrArg (· 2) e
    simp [chordPoint, hR.ne'] at hc hs
    have hsq : Real.sin (2 * Real.pi * s) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 := by
      rw [Real.sin_sq, Real.sin_sq, hc]
    simp only [mul_pow, hsq] at hs
    have hpos : (0 : ℝ) < rim g (chordAbscissa i) *
        √(collarRatio (rim g (chordAbscissa i) ^ 2 * Real.sin (2 * Real.pi * t) ^ 2)) :=
      mul_pos hR (Real.sqrt_pos.2 (collarRatio_spec.2.1 _))
    have hs' : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) :=
      mul_left_cancel₀ hpos.ne' (by linarith [hs])
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs')
    exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩
  · have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hd := ((contDiff_chordPoint g i).differentiable (by simp) t).hasDerivAt
    rw [ht] at hd
    have hp : ∀ l : Fin 3, HasDerivAt (fun u => chordPoint g i u l) 0 t := fun l =>
      (EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd |>.congr_deriv
        (by simp)
    have e1 := ((hp 1).congr_of_eventuallyEq (f₁ := fun u => rim g (chordAbscissa i) *
      Real.cos (2 * Real.pi * u)) (.of_forall fun u => by simp [chordPoint])).unique
        (hl.cos.const_mul (rim g (chordAbscissa i)))
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by simpa [hR.ne', Real.pi_ne_zero] using e1
    have hF : ContDiff ℝ ∞ fun u => √(collarRatio ((rim g (chordAbscissa i) * u) ^ 2)) :=
      contDiff_iff_contDiffAt.2 fun u => (collarRatio_spec.1.comp (by fun_prop)).contDiffAt.sqrt
        (collarRatio_spec.2.1 _).ne'
    have e2 := ((hp 2).congr_of_eventuallyEq (f₁ := fun u => rim g (chordAbscissa i) *
      Real.sin (2 * Real.pi * u) *
        √(collarRatio ((rim g (chordAbscissa i) * Real.sin (2 * Real.pi * u)) ^ 2)))
      (.of_forall fun u => by simp [chordPoint])).unique
        ((hl.sin.const_mul (rim g (chordAbscissa i))).mul
          (((hF.differentiable (by simp)) _).hasDerivAt.comp t hl.sin))
    have hcos : Real.cos (2 * Real.pi * t) ≠ 0 := fun h => by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      norm_num [h, hsin] at this
    simp [hsin, hR.ne', Real.pi_ne_zero, hcos,
      (Real.sqrt_pos.2 (collarRatio_spec.2.1 0)).ne'] at e2

/-- The closed curve over the chord behind the hole `i`. -/
def chordCurve (g : ℕ) {i : ℕ} (hi : i < g) : SimpleClosedCurve (𝓡 2) (Surface g) :=
  (exists_chordCurve hi).choose

/-- The coordinates of the points of the curve. -/
theorem incl_chordCurve (hi : i < g) (t : ℝ) : incl (chordCurve g hi t) = chordPoint g i t :=
  (exists_chordCurve hi).choose_spec t

/-- The curve is the whole section of the surface by its plane. -/
theorem range_chordCurve (hi : i < g) :
    (chordCurve g hi).range = {p | incl p 0 = chordAbscissa i} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨t, rfl⟩
    show incl (chordCurve g hi t) 0 = chordAbscissa i
    simp [incl_chordCurve, chordPoint]
  obtain ⟨hR, hR2⟩ := rim_chord hi
  set R := rim g (chordAbscissa i)
  set q := incl p with hq
  have hq0 : q 0 = chordAbscissa i := hp
  have h0 : profile g q - q 2 ^ 2 = 0 := toFun_incl p
  rw [profile_chord g hq0] at h0
  set T := (3 * (g : ℝ) + 2) ^ 2 - (chordAbscissa i ^ 2 + q 1 ^ 2) with hT
  have hK := collarRatio_spec.2.1 T
  have hT0 : 0 ≤ T := by
    by_contra h
    nlinarith [sq_nonneg (q 2), mul_neg_of_pos_of_neg hK (not_le.1 h)]
  have hy : q 1 / R ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hR, div_le_one hR]
    exact abs_le_of_sq_le_sq (by linarith) hR.le
  set θ := Real.arccos (q 1 / R)
  have hc : R * Real.cos θ = q 1 := by rw [Real.cos_arccos hy.1 hy.2]; field_simp
  have hs : (R * Real.sin θ) ^ 2 = T := by
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ -
      (R * Real.cos θ + q 1) * hc + hR2
  have hz : |q 2| = R * Real.sin θ * √(collarRatio T) := by
    rw [← Real.sqrt_sq_eq_abs, show q 2 ^ 2 = collarRatio T * T by linarith,
      Real.sqrt_mul hK.le, ← hs, Real.sqrt_sq (mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (Real.arccos_nonneg _) (Real.arccos_le_pi _)))]
    ring
  let σ : ℝ := if 0 ≤ q 2 then 1 else -1
  refine ⟨σ * θ / (2 * Real.pi), isEmbedding_incl.injective ?_⟩
  have e : 2 * Real.pi * (σ * θ / (2 * Real.pi)) = σ * θ := by
    field_simp [Real.pi_ne_zero]
  rw [incl_chordCurve, chordPoint, e, ← hq]
  ext i
  rcases le_or_gt 0 (q 2) with h | h
  · have : σ = 1 := if_pos h
    rw [abs_of_nonneg h] at hz
    fin_cases i <;> simp [this, hq0, hc, hs, hz, R]
  · have : σ = -1 := if_neg (not_le.2 h)
    rw [abs_of_neg h] at hz
    fin_cases i <;> simp [this, hq0, hc, hs, R]
    linarith [hz]

end Canon.StandardSurface

end
