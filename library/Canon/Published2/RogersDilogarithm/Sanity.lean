/-
Tests of the Rogers dilogarithm of real cross-ratios.
-/
import Canon.Published2.RogersDilogarithm
import Canon.Lemmas.ExtendedBloch.RealFiveTerm
import Canon.RingTheory.KTheory.PreBloch

/-!
# Tests of the Rogers dilogarithm of real cross-ratios

* Between `0` and `1` the values at `x` and `1 - x` add up to `-π² / 6`, the function has the
  derivative of the Rogers dilogarithm, and its limit at `1` is `0`.
* On real cross-ratios it changes its sign under `x ↦ 1 / x`, `x ↦ 1 - x` and `x ↦ x / (x - 1)`.
* The cochain depends only on the four lines, up to a linear map of the plane.  It is alternating
  and vanishes when two of the lines are equal.
* Its cross-ratio is that of the library, and it satisfies the five-term relation of the Rogers
  dilogarithm: its coboundary on five lines in cyclic order is the constant `π² / 12`.
-/

namespace Published2.RogersDilogarithm

open Filter Topology Set
open scoped Real

/-! ### On the interval from `0` to `1` -/

/-- The function is the real part of the principal Rogers dilogarithm. -/
theorem real_eq_principal (x : ℝ) : real x = (RogersSheets.principal x).re := by
  rw [real, Complex.rogersDilogAt, RogersSheets.principal]
  ring_nf

/-- The values at `x` and `1 - x`. -/
theorem real_one_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    real (1 - x) = -(π ^ 2 / 6) - real x := by
  have h := RogersSheets.principal_add_principal_one_sub (Complex.ofReal_mem_slitPlane.2 h0)
    (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.2 (sub_pos.2 h1))
  rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring] at h
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h2
  rw [real_eq_principal, real_eq_principal]
  push_cast
  linarith

/-- The derivative of the function, which is the integrand of the source. -/
theorem hasDerivAt_real {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt real (-(Real.log (1 - x) / x + Real.log x / (1 - x)) / 2) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (RogersSheets.hasDerivAt_principal_ofReal h0 h1)
  rw [Complex.reCLM_apply, Complex.ofReal_re] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall real_eq_principal)

/-- Value.  At `1 / 2` the function is `-π² / 12`. -/
theorem real_half : real (1 / 2) = -(π ^ 2 / 12) := by
  have h := real_one_sub (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- Value.  The limit at `0` is `-π² / 6`. -/
theorem tendsto_real_zero : Tendsto real (𝓝[>] 0) (𝓝 (-(π ^ 2 / 6))) := by
  have h := (Complex.continuous_re.tendsto _).comp RogersSheets.tendsto_principal_zero
  rw [show -((π : ℂ) ^ 2 / 6) = ((-(π ^ 2 / 6) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re] at h
  exact h.congr fun x => (real_eq_principal x).symm

/-- Value.  The limit at `1` is `0`. -/
theorem tendsto_real_one : Tendsto real (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 (mem_Iio.1 hx)
  have h2 := (tendsto_real_zero.comp h1).const_sub (-(π ^ 2 / 6))
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [Function.comp_apply, real_one_sub hx.1 hx.2, sub_sub_cancel]

/-! ### On real cross-ratios -/

/-- The value between `0` and `1`. -/
theorem ofRatio_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ofRatio x = real x + π ^ 2 / 12 :=
  if_pos ⟨h0, h1⟩

/-- The value above `1`. -/
theorem ofRatio_of_one_lt {x : ℝ} (h : 1 < x) : ofRatio x = -(real x⁻¹ + π ^ 2 / 12) := by
  rw [ofRatio, if_neg fun h' => h'.2.not_gt h, if_pos h]

/-- The value at a negative number. -/
theorem ofRatio_of_neg {x : ℝ} (h : x < 0) :
    ofRatio x = -(real (x / (x - 1)) + π ^ 2 / 12) := by
  rw [ofRatio, if_neg fun h' => h'.1.not_gt h, if_neg (by linarith), if_pos h]

/-- The default at `0`. -/
theorem ofRatio_zero : ofRatio 0 = 0 := by simp [ofRatio]

/-- The default at `1`. -/
theorem ofRatio_one : ofRatio 1 = 0 := by simp [ofRatio]

/-- The sign changes when the cross-ratio is inverted. -/
theorem ofRatio_inv (x : ℝ) : ofRatio x⁻¹ = -ofRatio x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : x⁻¹ < 0 := inv_lt_zero.2 h
    have hx : x - 1 < 0 := by linarith
    have h2 : x⁻¹ / (x⁻¹ - 1) = 1 - x / (x - 1) := by
      have h3 : x⁻¹ - 1 ≠ 0 := by linarith
      have h4 := h.ne
      have h5 := hx.ne
      rw [div_eq_iff h3]
      field_simp
      ring
    rw [ofRatio_of_neg h, ofRatio_of_neg h1, h2, real_one_sub (div_pos_of_neg_of_neg h hx)
      (by rw [div_lt_one_of_neg hx]; linarith)]
    ring
  · simp [ofRatio_zero]
  · rcases lt_trichotomy x 1 with h1 | rfl | h1
    · rw [ofRatio_of_one_lt ((one_lt_inv₀ h).2 h1), ofRatio_of_mem h h1, inv_inv]
    · simp [ofRatio_one]
    · rw [ofRatio_of_one_lt h1, ofRatio_of_mem (inv_pos.2 h) (inv_lt_one_of_one_lt₀ h1), neg_neg]

/-- The sign changes when the cross-ratio is subtracted from `1`. -/
theorem ofRatio_one_sub (x : ℝ) : ofRatio (1 - x) = -ofRatio x := by
  have key : ∀ y : ℝ, 1 < y → ofRatio (1 - y) = -ofRatio y := fun y hy => by
    have h0 : 0 < y := by linarith
    have h2 : (1 - y) / (1 - y - 1) = 1 - y⁻¹ := by
      have h3 : 1 - y - 1 ≠ 0 := by linarith
      rw [div_eq_iff h3]
      field_simp
      ring
    rw [ofRatio_of_one_lt hy, ofRatio_of_neg (by linarith), h2,
      real_one_sub (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ hy)]
    ring
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 := key (1 - x) (by linarith)
    rw [sub_sub_cancel] at h1
    rw [h1, neg_neg]
  · simp [ofRatio_zero, ofRatio_one]
  · rcases lt_trichotomy x 1 with h1 | rfl | h1
    · rw [ofRatio_of_mem h h1, ofRatio_of_mem (sub_pos.2 h1) (by linarith), real_one_sub h h1]
      ring
    · simp [ofRatio_zero, ofRatio_one]
    · exact key x h1

/-- The sign changes under `x ↦ x / (x - 1)`. -/
theorem ofRatio_div_sub_one {x : ℝ} (hx : x ≠ 1) : ofRatio (x / (x - 1)) = -ofRatio x := by
  have h : x / (x - 1) = 1 - (1 - x)⁻¹ := by
    have h1 : x - 1 ≠ 0 := sub_ne_zero.2 hx
    have h2 : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
    field_simp
    ring
  rw [h, ofRatio_one_sub, ofRatio_inv, ofRatio_one_sub, neg_neg]

/-! ### On vectors of the plane -/

/-- The determinant of two vectors. -/
theorem det_pair (a b : Fin 2 → ℝ) : (Matrix.of ![a, b]).det = a 0 * b 1 - a 1 * b 0 := by
  simp [Matrix.det_fin_two]

/-- The value does not change when the vectors are multiplied by numbers other than `0`: the cochain
depends only on the lines spanned by the vectors. -/
theorem cochain_smul (v : Fin 4 → Fin 2 → ℝ) {c : Fin 4 → ℝ} (hc : ∀ i, c i ≠ 0) :
    cochain (fun i => c i • v i) = cochain v := by
  rw [cochain, cochain]
  congr 1
  simp only [det_pair, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (mul_div_mul_left _ _
    (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (mul_ne_zero (hc 2) (hc 3))))
  congr 1 <;> ring

/-- The value does not change under invertible linear maps of the plane. -/
theorem cochain_mulVec (v : Fin 4 → Fin 2 → ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    cochain (fun i => A.mulVec (v i)) = cochain v := by
  rw [cochain, cochain]
  congr 1
  have h : ∀ a b : Fin 2 → ℝ, (Matrix.of ![A.mulVec a, A.mulVec b]).det =
      A.det * (Matrix.of ![a, b]).det := fun a b => by
    rw [det_pair, det_pair, Matrix.det_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [h]
  refine Eq.trans ?_ (mul_div_mul_left _ _ (mul_ne_zero hA hA))
  congr 1 <;> ring

/-- The cochain vanishes when two of the four vectors are linearly dependent. -/
theorem cochain_eq_zero {v : Fin 4 → Fin 2 → ℝ} {i j : Fin 4} (hij : i ≠ j)
    (h : (Matrix.of ![v i, v j]).det = 0) : cochain v = 0 := by
  wlog hlt : i < j generalizing i j
  · refine this hij.symm ?_ (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    rw [det_pair] at h ⊢
    linarith
  have hp : (Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 3, v 0]).det -
      (Matrix.of ![v 2, v 0]).det * (Matrix.of ![v 3, v 1]).det =
        -((Matrix.of ![v 0, v 1]).det * (Matrix.of ![v 2, v 3]).det) := by
    simp only [det_pair]
    ring
  have hs : ∀ a b : Fin 2 → ℝ, (Matrix.of ![a, b]).det = 0 → (Matrix.of ![b, a]).det = 0 :=
    fun a b hab => by
      rw [det_pair] at hab ⊢
      linarith
  rw [cochain]
  have hone : (Matrix.of ![v 0, v 1]).det = 0 ∨ (Matrix.of ![v 2, v 3]).det = 0 → ofRatio
      ((Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 3, v 0]).det /
        ((Matrix.of ![v 2, v 0]).det * (Matrix.of ![v 3, v 1]).det)) = 0 := fun h' => by
    rw [mul_eq_zero.2 h', neg_zero, sub_eq_zero] at hp
    rw [hp]
    by_cases h0 : (Matrix.of ![v 2, v 0]).det * (Matrix.of ![v 3, v 1]).det = 0
    · rw [h0, div_zero, ofRatio_zero]
    · rw [div_self h0, ofRatio_one]
  fin_cases i <;> fin_cases j <;> simp at hlt
  · exact hone (Or.inl h)
  · rw [hs (v 0) (v 2) h, zero_mul, div_zero, ofRatio_zero]
  · rw [hs (v 0) (v 3) h, mul_zero, zero_div, ofRatio_zero]
  · rw [hs (v 1) (v 2) h, zero_mul, zero_div, ofRatio_zero]
  · rw [hs (v 1) (v 3) h, mul_zero, div_zero, ofRatio_zero]
  · exact hone (Or.inr h)

/-- The sign changes when two of the vectors are exchanged. -/
theorem cochain_swap (v : Fin 4 → Fin 2 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    cochain (v ∘ Equiv.swap i j) = -cochain v := by
  have h1 : ∀ a b : ℝ, ofRatio (b / a) = -ofRatio (a / b) := fun a b => by
    rw [← ofRatio_inv, inv_div]
  have h2 : ∀ a b : ℝ, ofRatio ((a - b) / -b) = -ofRatio (a / b) := fun a b => by
    rcases eq_or_ne b 0 with rfl | hb
    · simp [ofRatio_zero]
    · rw [← ofRatio_one_sub, div_neg, sub_div, div_self hb, neg_sub]
  have h3 : ∀ a b : ℝ, ofRatio (-a / (b - a)) = -ofRatio (a / b) := fun a b => by
    rcases eq_or_ne b 0 with rfl | hb
    · rcases eq_or_ne a 0 with rfl | ha
      · simp [ofRatio_zero]
      · rw [zero_sub, div_self (neg_ne_zero.2 ha), div_zero, ofRatio_one, ofRatio_zero, neg_zero]
    · rcases eq_or_ne a b with rfl | hab
      · rw [sub_self, div_zero, div_self hb, ofRatio_one, ofRatio_zero, neg_zero]
      · rw [← ofRatio_div_sub_one fun h => hab ((div_eq_one_iff_eq hb).1 h)]
        congr 1
        have h4 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
        have h5 : a / b - 1 ≠ 0 := by
          rw [div_sub_one hb]
          exact div_ne_zero (sub_ne_zero.2 hab) hb
        rw [div_eq_div_iff h4 h5]
        field_simp
        ring
  set a := (Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 3, v 0]).det with ha
  set b := (Matrix.of ![v 2, v 0]).det * (Matrix.of ![v 3, v 1]).det with hb
  wlog hlt : i < j generalizing i j
  · rw [Equiv.swap_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  fin_cases i <;> fin_cases j <;> simp at hlt
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h1 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb]
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h2 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb] <;> ring
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h3 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb] <;> ring
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h3 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb] <;> ring
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h2 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb] <;> ring
  · refine Eq.trans (congrArg ofRatio (congrArg₂ (· / ·) ?_ ?_)) (h1 a b) <;>
      simp [Equiv.swap_apply_def, det_pair, ha, hb] <;> ring

/-- The cochain is alternating: a permutation of the four vectors multiplies it by its sign. -/
theorem cochain_perm (v : Fin 4 → Fin 2 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    cochain (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) * cochain v := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hxy ih =>
    have h : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [h, ih, cochain_swap v hxy, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

/-- On four real numbers the cross-ratio in the cochain is the cross-ratio of the library. -/
theorem cochain_eq_ofRatio_crossRatio (x : Fin 4 → ℝ) :
    cochain (fun i => ![x i, 1]) = ofRatio (PreBloch.crossRatio ((x 0 : ℂ) : OnePoint ℂ)
      ((x 1 : ℂ) : OnePoint ℂ) ((x 2 : ℂ) : OnePoint ℂ) ((x 3 : ℂ) : OnePoint ℂ)).re := by
  have h : ∀ a b : ℝ, PreBloch.det ((a : ℂ) : OnePoint ℂ) ((b : ℂ) : OnePoint ℂ) =
      ((Matrix.of ![![a, 1], ![b, 1]]).det : ℝ) := fun a b => by
    rw [det_pair]
    simp [PreBloch.det, PreBloch.coord]
  rw [cochain, PreBloch.crossRatio, h, h, h, h, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, mul_comm (Matrix.det _) (Matrix.det _),
    mul_comm (Matrix.det (Matrix.of ![![x 2, 1], ![x 0, 1]]))]

/-- The value of the cochain on four real numbers in increasing order. -/
theorem cochain_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {v : Fin 4 → Fin 2 → ℝ} (hv : v = ![![a, 1], ![b, 1], ![c, 1], ![d, 1]]) :
    0 < (c - b) * (d - a) / ((c - a) * (d - b)) ∧ (c - b) * (d - a) / ((c - a) * (d - b)) < 1 ∧
      cochain v = real ((c - b) * (d - a) / ((c - a) * (d - b))) + π ^ 2 / 12 := by
  have h1 : 0 < c - b := by linarith
  have h2 : 0 < d - a := by linarith
  have h3 : 0 < c - a := by linarith
  have h4 : 0 < d - b := by linarith
  have h5 : 0 < (c - b) * (d - a) / ((c - a) * (d - b)) := by positivity
  have h6 : (c - b) * (d - a) / ((c - a) * (d - b)) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hcd)]
  refine ⟨h5, h6, ?_⟩
  rw [← ofRatio_of_mem h5 h6, cochain, hv]
  simp

/-- **Five-term relation.**  For five real numbers in increasing order the coboundary of the cochain
is the constant `π² / 12`. -/
theorem sum_cochain {x : Fin 5 → ℝ} (hx : StrictMono x) :
    ∑ i : Fin 5, (-1) ^ (i : ℕ) * cochain (fun j => ![x (i.succAbove j), 1]) = π ^ 2 / 12 := by
  have l0 : x 0 < x 1 := hx (by decide)
  have l1 : x 1 < x 2 := hx (by decide)
  have l2 : x 2 < x 3 := hx (by decide)
  have l3 : x 3 < x 4 := hx (by decide)
  have hv : ∀ (i : Fin 5), (fun j => ![x (i.succAbove j), 1]) = ![![x (i.succAbove 0), 1],
      ![x (i.succAbove 1), 1], ![x (i.succAbove 2), 1], ![x (i.succAbove 3), 1]] := fun i => by
    funext j
    fin_cases j <;> rfl
  obtain ⟨p0, q0, c0⟩ := cochain_of_lt l1 l2 l3 (hv 0)
  obtain ⟨p1, q1, c1⟩ := cochain_of_lt (l0.trans l1) l2 l3 (hv 1)
  obtain ⟨p2, q2, c2⟩ := cochain_of_lt l0 (l1.trans l2) l3 (hv 2)
  obtain ⟨p3, q3, c3⟩ := cochain_of_lt l0 l1 (l2.trans l3) (hv 3)
  obtain ⟨p4, q4, c4⟩ := cochain_of_lt l0 l1 l2 (hv 4)
  have h := congrArg Complex.re (RogersSheets.principal_five_term ⟨p0, q0⟩ ⟨p2, q2⟩)
  have n01 := (sub_pos.2 l0).ne'
  have n02 := (sub_pos.2 (l0.trans l1)).ne'
  have n03 := (sub_pos.2 (l0.trans (l1.trans l2))).ne'
  have n13 := (sub_pos.2 (l1.trans l2)).ne'
  have n14 := (sub_pos.2 (l1.trans (l2.trans l3))).ne'
  have n23 := (sub_pos.2 l2).ne'
  have n24 := (sub_pos.2 (l2.trans l3)).ne'
  have n34 := (sub_pos.2 l3).ne'
  set X := (x 3 - x 2) * (x 4 - x 1) / ((x 3 - x 1) * (x 4 - x 2)) with hX
  set Y := (x 3 - x 1) * (x 4 - x 0) / ((x 3 - x 0) * (x 4 - x 1)) with hY
  have e1 : X * Y = (x 3 - x 2) * (x 4 - x 0) / ((x 3 - x 0) * (x 4 - x 2)) := by
    rw [hX, hY]
    field_simp
  have hXY : 1 - X * Y = (x 2 - x 0) * (x 4 - x 3) / ((x 3 - x 0) * (x 4 - x 2)) := by
    rw [e1]
    field_simp
    ring
  have e3 : Y * (1 - X) / (1 - X * Y) =
      (x 2 - x 1) * (x 4 - x 0) / ((x 2 - x 0) * (x 4 - x 1)) := by
    have : 1 - X = (x 2 - x 1) * (x 4 - x 3) / ((x 3 - x 1) * (x 4 - x 2)) := by
      rw [hX]
      field_simp
      ring
    rw [hXY, this, hY]
    field_simp
  have e4 : X * (1 - Y) / (1 - X * Y) =
      1 - (x 2 - x 1) * (x 3 - x 0) / ((x 2 - x 0) * (x 3 - x 1)) := by
    have : 1 - Y = (x 1 - x 0) * (x 4 - x 3) / ((x 3 - x 0) * (x 4 - x 1)) := by
      rw [hY]
      field_simp
      ring
    rw [hXY, this, hX]
    field_simp
    ring
  rw [e3, e4, e1, show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring] at h
  simp only [Complex.add_re, Complex.ofReal_re] at h
  have hc := fun t : ℝ => real_eq_principal t
  have h4 := real_one_sub p4 q4
  have hs : ∀ a b c d e : ℝ, (-1) ^ ((0 : Fin 5) : ℕ) * a + (-1) ^ ((1 : Fin 5) : ℕ) * b +
      (-1) ^ ((2 : Fin 5) : ℕ) * c + (-1) ^ ((3 : Fin 5) : ℕ) * d + (-1) ^ ((4 : Fin 5) : ℕ) * e =
        a - b + c - d + e := fun a b c d e => by
    norm_num
    ring
  rw [Fin.sum_univ_five, c0, c1, c2, c3, c4, hs]
  have h5 := hc ((x 3 - x 2) * (x 4 - x 0) / ((x 3 - x 0) * (x 4 - x 2)))
  have h6 := hc ((x 2 - x 1) * (x 4 - x 0) / ((x 2 - x 0) * (x 4 - x 1)))
  have h7 := hc (1 - (x 2 - x 1) * (x 3 - x 0) / ((x 2 - x 0) * (x 3 - x 1)))
  linarith [hc X, hc Y]

end Published2.RogersDilogarithm
