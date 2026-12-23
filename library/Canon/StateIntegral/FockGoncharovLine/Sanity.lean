/-
Tests for the quantum dilogarithm of Fock and Goncharov on the line.
-/
import Canon.StateIntegral.FockGoncharovLine
import Canon.StateIntegral.Dilogarithm.Sanity
import Canon.Lemmas.FurtherTheory.StateIntegral.PhiPlane
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.InversionPlane
import Canon.Lemmas.StateIntegral.LineLimits
import Canon.Lemmas.StateIntegral.PhiProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tests for `Φ^ħ` on the plane and on the line

* it is the inverse of `Φ_b` at `z / 2πb`, `b = √ħ`, and the source's integral;
* it has the source's inversion formula;
* for `ħ ≤ 0` it is the constant `1`;
* it is the restriction of the meromorphic function `Φ^ħ`, and determines it;
* on the plane that function has the properties (B0), (B2)–(B5), (B7), (B8), (B9) of the source.
-/

noncomputable section

open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace Complex.FockGoncharovPhiSanity

/-- It is the inverse of `Φ_b` at `z / 2πb`. -/
theorem fockGoncharovPhiLine_apply {ħ : ℝ} (hħ : 0 < ħ) (z : ℝ) :
    fockGoncharovPhiLine ħ z =
      (faddeevPhi (Real.sqrt ħ) ((z / (2 * π * Real.sqrt ħ) : ℝ) : ℂ))⁻¹ := by
  have hb : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
  have h1 := StateIntegral.norm_faddeevPhi_real hb (z / (2 * π * Real.sqrt ħ))
  have h : fockGoncharovPhiLine ħ z =
      conj (faddeevPhi (Real.sqrt ħ) ((z / (2 * π * Real.sqrt ħ) : ℝ) : ℂ)) := by
    rw [fockGoncharovPhiLine, faddeevPhiLine, dif_pos hb.ne']
    rfl
  rw [h]
  exact eq_inv_of_mul_eq_one_left (by rw [conj_mul', h1]; simp)

/-- It is the exponential of the source's contour integral. -/
theorem fockGoncharovPhiLine_eq_integral {ħ : ℝ} (hħ : 0 < ħ) (z : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ħ * h < 1 ∧ fockGoncharovPhiLine ħ z =
      exp (-(1 / 4) * ∫ t : ℝ, exp (-I * ((t : ℂ) + h * I) * z) /
        (sinh (π * ((t : ℂ) + h * I)) * sinh (π * ħ * ((t : ℂ) + h * I)) *
          ((t : ℂ) + h * I))) := by
  set b := Real.sqrt ħ with hbdef
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hbb : b * b = ħ := Real.mul_self_sqrt hħ.le
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  refine ⟨min b b⁻¹ / (2 * b), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith [min_le_left b b⁻¹]
  · rw [← hbb, show b * b * (min b b⁻¹ / (2 * b)) = b * min b b⁻¹ / 2 by field_simp]
    have := mul_le_mul_of_nonneg_left (min_le_right b b⁻¹) hb.le
    rw [mul_inv_cancel₀ hb.ne'] at this
    linarith
  · rw [fockGoncharovPhiLine_apply hħ, StateIntegral.faddeevPhi_eq hb
      (by simp only [ofReal_im, abs_zero]; positivity), ← exp_neg]
    congr 1
    set a : ℝ := π * b
    have ha : 0 < a := by positivity
    have key : ∀ t : ℝ, a • StateIntegral.phiKernel b ((z / (2 * π * b) : ℝ) : ℂ)
        ((a * t : ℝ) + (π * min b b⁻¹ / 2 : ℝ) * I) =
      (1 / 4 : ℂ) * (exp (-I * ((t : ℂ) + (min b b⁻¹ / (2 * b) : ℝ) * I) * z) /
        (sinh (π * ((t : ℂ) + (min b b⁻¹ / (2 * b) : ℝ) * I)) *
          sinh (π * ħ * ((t : ℂ) + (min b b⁻¹ / (2 * b) : ℝ) * I)) *
          ((t : ℂ) + (min b b⁻¹ / (2 * b) : ℝ) * I))) := by
      intro t
      set p : ℂ := (t : ℂ) + (min b b⁻¹ / (2 * b) : ℝ) * I
      have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hw : ((a * t : ℝ) : ℂ) + (π * min b b⁻¹ / 2 : ℝ) * I = π * b * p := by
        simp only [a, p]
        push_cast
        field_simp
      rw [hw, StateIntegral.phiKernel, Complex.real_smul, show (a : ℂ) = π * b by simp [a],
        show (ħ : ℂ) = b * b by rw [← hbb]; push_cast; rfl,
        show -2 * I * ((z / (2 * π * b) : ℝ) : ℂ) * (π * b * p) = -I * p * z by
          push_cast; field_simp,
        show (b : ℂ) * (π * b * p) = π * (b * b) * p by ring,
        show (π : ℂ) * b * p / b = π * p by field_simp]
      field_simp
    rw [neg_mul, neg_inj, ← integral_const_mul]
    simp only [← key]
    rw [integral_smul, Measure.integral_comp_mul_left (fun u : ℝ => StateIntegral.phiKernel b _
      ((u : ℂ) + (π * min b b⁻¹ / 2 : ℝ) * I)), abs_of_pos (inv_pos.2 ha), smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul]

/-- The inversion formula of the source. -/
theorem fockGoncharovPhiLine_mul_neg {ħ : ℝ} (hħ : 0 < ħ) (z : ℝ) :
    fockGoncharovPhiLine ħ z * fockGoncharovPhiLine ħ (-z) =
      exp ((z : ℂ) ^ 2 / (4 * π * I * ħ)) * exp (-(π * I / 12) * ((ħ : ℂ) + (ħ : ℂ)⁻¹)) := by
  have hb : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
  rw [fockGoncharovPhiLine_apply hħ, fockGoncharovPhiLine_apply hħ, ← mul_inv, neg_div,
    ofReal_neg, StateIntegral.faddeevPhi_mul_neg hb
      (by simp only [ofReal_im, abs_zero]; positivity), ← exp_add, ← exp_neg, ← exp_add]
  congr 1
  have hs : ((Real.sqrt ħ : ℝ) : ℂ) ^ 2 = ħ := by
    exact_mod_cast Real.sq_sqrt hħ.le
  push_cast
  rw [div_pow, mul_pow, hs]
  have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  field_simp
  rw [I_sq]
  ring

/-- Outside the domain it is the constant `1`. -/
theorem fockGoncharovPhiLine_of_nonpos {ħ : ℝ} (hħ : ħ ≤ 0) : fockGoncharovPhiLine ħ = 1 := by
  ext z
  simp [fockGoncharovPhiLine, faddeevPhiLine, Real.sqrt_eq_zero_of_nonpos hħ]

end Complex.FockGoncharovPhiSanity

namespace FurtherTheory.FockGoncharovPhiSanity

open Filter Topology QuantumDilogarithm

variable {ħ : ℝ}

/-- The factor between `z` and the argument of `Φ_b`. -/
theorem scale_ne_zero (hħ : 0 < ħ) : (2 * π * Real.sqrt ħ : ℂ) ≠ 0 := by
  have : (Real.sqrt ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [*]

/-- The square of `√ħ`, as a complex number. -/
theorem sqrt_mul_sqrt (hħ : 0 < ħ) : (Real.sqrt ħ : ℂ) * Real.sqrt ħ = ħ := by
  exact_mod_cast Real.mul_self_sqrt hħ.le

/-- For `ħ ≤ 0` it is the constant `1`. -/
theorem fockGoncharovPhi_of_nonpos (hħ : ħ ≤ 0) (z : ℂ) : fockGoncharovPhi ħ z = 1 := by
  rw [fockGoncharovPhi, Real.sqrt_eq_zero_of_nonpos hħ,
    StateIntegral.DilogarithmSanity.faddeevPhi_zero_left, inv_one]

/-- **The function on the line is the restriction to real arguments.** -/
theorem fockGoncharovPhiLine_eq_restrict (ħ z : ℝ) :
    fockGoncharovPhiLine ħ z = fockGoncharovPhi ħ z := by
  rcases le_or_gt ħ 0 with h | h
  · rw [fockGoncharovPhi_of_nonpos h, Complex.FockGoncharovPhiSanity.fockGoncharovPhiLine_of_nonpos h]
    rfl
  · rw [Complex.FockGoncharovPhiSanity.fockGoncharovPhiLine_apply h, fockGoncharovPhi]
    push_cast
    rfl

/-- (B7) It is meromorphic on the whole plane. -/
theorem meromorphicAt_fockGoncharovPhi (hħ : 0 < ħ) (z : ℂ) :
    MeromorphicAt (fockGoncharovPhi ħ) z := by
  have h := (meromorphicAt_affine (Real.sqrt_pos.2 hħ) (2 * π * Real.sqrt ħ)⁻¹ 0 z).inv
  exact h.congr (.of_forall fun u => by simp [fockGoncharovPhi, div_eq_inv_mul])

/-- After an affine change of variable it is meromorphic. -/
theorem meromorphicAt_fockGoncharovPhi_affine (hħ : 0 < ħ) (k c z : ℂ) :
    MeromorphicAt (fun u => fockGoncharovPhi ħ (k * u + c)) z :=
  (meromorphicAt_fockGoncharovPhi hħ (k * z + c)).comp_analyticAt (g := fun u => k * u + c)
    (by fun_prop)

/-- An affine map keeps punctured neighbourhoods. -/
theorem eventually_affine {P : ℂ → Prop} (k c : ℂ) (hk : k ≠ 0)
    (h : ∀ z, ∀ᶠ u in 𝓝[≠] z, P u) (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, P (k * u + c) := by
  refine Tendsto.eventually ?_ (h (k * z + c))
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℂ => k * u + c).tendsto
    z).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
  simpa [hk] using hu

/-- A property of real numbers near the origin holds frequently near it. -/
theorem frequently_of_real {P : ℂ → Prop} (h : ∀ x : ℝ, P x) : ∃ᶠ u in 𝓝[≠] (0 : ℂ), P u := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have := continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (x := (0 : ℝ)) (s := {0}ᶜ) (t := {(0 : ℂ)}ᶜ) fun x hx => by simpa using hx
    simpa using this
  exact ht.frequently (Eventually.of_forall h).frequently

/-- **The values on the line determine the meromorphic function.** -/
theorem eq_of_meromorphic_extension (hħ : 0 < ħ) {g : ℂ → ℂ} (hg : ∀ z, MeromorphicAt g z)
    (h : ∀ x : ℝ, g x = fockGoncharovPhiLine ħ x) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, g u = fockGoncharovPhi ħ u :=
  eventually_eq hg (meromorphicAt_fockGoncharovPhi hħ) (frequently_of_real fun x => by
    rw [h, fockGoncharovPhiLine_eq_restrict]) z

/-- The strip of the integral formula in the variable `z`. -/
theorem abs_im_scale_lt (hħ : 0 < ħ) {z : ℂ} (hz : |z.im| < π * (1 + ħ)) :
    |(z / (2 * π * Real.sqrt ħ)).im| < (Real.sqrt ħ + (Real.sqrt ħ)⁻¹) / 2 := by
  set b := Real.sqrt ħ with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 hħ
  have hbb : b * b = ħ := Real.mul_self_sqrt hħ.le
  rw [show z / (2 * π * (b : ℂ)) = z / ((2 * π * b : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im,
    abs_div, abs_of_pos (by positivity : 0 < 2 * π * b), div_lt_iff₀ (by positivity),
    show (b + b⁻¹) / 2 * (2 * π * b) = π * (1 + ħ) by rw [← hbb]; field_simp; ring]
  exact hz

/-- **The source's integral formula**, in its strip and along each admissible height. -/
theorem fockGoncharovPhi_eq_integral (hħ : 0 < ħ) {z : ℂ} (hz : |z.im| < π * (1 + ħ)) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (h2 : ħ * h < 1) :
    fockGoncharovPhi ħ z =
      exp (-(1 / 4) * ∫ t : ℝ, exp (-I * ((t : ℂ) + h * I) * z) /
        (sinh (π * ((t : ℂ) + h * I)) * sinh (π * ħ * ((t : ℂ) + h * I)) *
          ((t : ℂ) + h * I))) := by
  set b := Real.sqrt ħ with hbdef
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hbb : b * b = ħ := Real.mul_self_sqrt hħ.le
  set a : ℝ := π * b with had
  have ha : 0 < a := mul_pos Real.pi_pos hb
  have hH : StateIntegral.IsPhiHeight b (a * h) := by
    refine ⟨(mul_pos ha h0).ne', ?_, ?_⟩ <;> rw [abs_of_pos (mul_pos ha h0), had]
    · calc π * b * h * b = π * (ħ * h) := by rw [← hbb]; ring
        _ < π := mul_lt_of_lt_one_right Real.pi_pos h2
    · rw [show π * b * h / b = π * h by field_simp]
      exact mul_lt_of_lt_one_right Real.pi_pos h1
  rw [fockGoncharovPhi, ← hbdef,
    StateIntegral.faddeevPhi_eq_of_height hb hH (mul_pos ha h0) (abs_im_scale_lt hħ hz), ← exp_neg]
  congr 1
  have key : ∀ t : ℝ, StateIntegral.phiKernel b (z / (2 * π * b))
      (((a * t : ℝ) : ℂ) + (a * h : ℝ) * I) * a =
      (1 / 4 : ℂ) * (exp (-I * ((t : ℂ) + h * I) * z) /
        (sinh (π * ((t : ℂ) + h * I)) * sinh (π * ħ * ((t : ℂ) + h * I)) *
          ((t : ℂ) + h * I))) := by
    intro t
    set p : ℂ := (t : ℂ) + h * I
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hw : ((a * t : ℝ) : ℂ) + (a * h : ℝ) * I = π * b * p := by
      simp only [p, had]
      push_cast
      ring
    rw [hw, StateIntegral.phiKernel, show (a : ℂ) = π * b by simp [had],
      show (ħ : ℂ) = b * b by rw [← hbb]; push_cast; rfl,
      show -2 * I * (z / (2 * π * b)) * (π * b * p) = -I * p * z by field_simp,
      show (b : ℂ) * (π * b * p) = π * (b * b) * p by ring,
      show (π : ℂ) * b * p / b = π * p by field_simp]
    field_simp
  rw [neg_mul, neg_inj, ← integral_const_mul]
  simp only [← key]
  rw [integral_mul_const, Measure.integral_comp_mul_left (fun u : ℝ =>
    StateIntegral.phiKernel b _ ((u : ℂ) + (a * h : ℝ) * I)), abs_of_pos (inv_pos.2 ha), real_smul,
    ofReal_inv]
  field_simp [ofReal_ne_zero.2 ha.ne']
  rw [← hbdef]

/-- (B0) Along each parallel to the real axis in the strip it tends to `1` at the left. -/
theorem tendsto_fockGoncharovPhi_atBot (hħ : 0 < ħ) {y : ℝ} (hy : |y| < π * (1 + ħ)) :
    Tendsto (fun x : ℝ => fockGoncharovPhi ħ (x + y * I)) atBot (𝓝 1) := by
  set b := Real.sqrt ħ with hb'
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hw : ∀ x : ℝ, |((x : ℂ) + y * I).im| < π * (1 + ħ) := fun x => by simpa using hy
  have hd := abs_im_scale_lt hħ (z := ((0 : ℝ) : ℂ) + y * I) (hw 0)
  have hr : Tendsto (fun x : ℝ => -(x / (2 * π * b))) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const (by positivity))
  have h := (((continuous_exp.tendsto _).comp
    ((StateIntegral.tendsto_phiLog hb hd).comp hr)).inv₀ (exp_ne_zero _))
  rw [exp_zero, inv_one] at h
  refine h.congr fun x => ?_
  rw [fockGoncharovPhi, ← hb', StateIntegral.faddeevPhi_eq hb (abs_im_scale_lt hħ (hw x))]
  simp only [Function.comp_apply, StateIntegral.phiLog]
  congr 3
  funext t
  congr 1
  push_cast
  ring

/-- (B2) The inversion formula, at every point which is neither a pole nor a zero. -/
theorem fockGoncharovPhi_mul_neg (hħ : 0 < ħ) {z : ℂ}
    (hz : fockGoncharovPhi ħ z * fockGoncharovPhi ħ (-z) ≠ 0) :
    fockGoncharovPhi ħ z * fockGoncharovPhi ħ (-z) =
      exp (z ^ 2 / (4 * π * I * ħ)) * exp (-(π * I / 12) * ((ħ : ℂ) + (ħ : ℂ)⁻¹)) := by
  have hb : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
  simp only [fockGoncharovPhi, neg_div, ← mul_inv, inv_eq_zero, ne_eq] at hz ⊢
  rw [StateIntegral.faddeevPhi_mul_neg_of_ne_zero hb hz, StateIntegral.faddeevPhi_zero hb, sq,
    ← exp_add, ← exp_add, ← exp_neg, ← exp_add]
  congr 1
  rw [sq (Real.sqrt ħ : ℂ), sqrt_mul_sqrt hħ, div_pow, mul_pow, sq (Real.sqrt ħ : ℂ),
    sqrt_mul_sqrt hħ]
  have : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  rw [I_sq]
  ring

/-- (B3) Complex conjugation inverts it. -/
theorem fockGoncharovPhi_conj (ħ : ℝ) (z : ℂ) :
    fockGoncharovPhi ħ (conj z) = (conj (fockGoncharovPhi ħ z))⁻¹ := by
  simp only [fockGoncharovPhi, map_inv₀, inv_inv]
  rw [show conj z / (2 * (π : ℂ) * Real.sqrt ħ) = conj (z / (2 * π * Real.sqrt ħ)) by simp [map_ofNat],
    StateIntegral.DilogarithmSanity.faddeevPhi_conj, inv_inv]

/-- (B4) The duality `ħ ↔ 1/ħ`. -/
theorem fockGoncharovPhi_inv (hħ : 0 < ħ) (z : ℂ) :
    fockGoncharovPhi ħ⁻¹ (z / ħ) = fockGoncharovPhi ħ z := by
  rw [fockGoncharovPhi, fockGoncharovPhi, Real.sqrt_inv, StateIntegral.DilogarithmSanity.faddeevPhi_inv]
  congr 2
  rw [← sqrt_mul_sqrt hħ]
  have := scale_ne_zero hħ
  have : (Real.sqrt ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  push_cast
  field_simp

/-- (B5) The difference equation in the step `2πiħ`, as an identity of meromorphic functions. -/
theorem fockGoncharovPhi_add_two_pi_I_mul (hħ : 0 < ħ) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, fockGoncharovPhi ħ (u + 2 * π * I * ħ) =
      fockGoncharovPhi ħ u * (1 + exp (π * I * ħ) * exp u) := by
  set b := Real.sqrt ħ with hb'
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hbb : (b : ℂ) * b = ħ := sqrt_mul_sqrt hħ
  have hF : ∀ w, ∀ᶠ u in 𝓝[≠] w, 1 + exp (2 * π * b * u) ≠ 0 := fun w => by
    rcases (AnalyticAt.meromorphicAt (f := fun u : ℂ => 1 + exp (2 * π * b * u))
      (by fun_prop : AnalyticAt ℂ _ w)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨u, hu, hu'⟩ := ((eventually_eq_zero (fun v => AnalyticAt.meromorphicAt
        (by fun_prop : AnalyticAt ℂ (fun u : ℂ => 1 + exp (2 * π * b * u)) v))
        h.frequently 0).and (nhdsWithin_le_nhds ((by fun_prop : Continuous fun u : ℂ =>
          1 + exp (2 * π * b * u)).continuousAt.eventually_ne (by norm_num : (1 + exp (2 * π * b * 0) : ℂ) ≠ 0)))).exists
      exact hu' hu
    · exact h
  filter_upwards [eventually_affine (2 * π * (b : ℂ))⁻¹ (b / 2 * I)
    (by simp [hbC, hπ]) (fun w => (eventually_sub_half hb (Or.inl rfl) w).and (hF w)) z]
    with u ⟨hu, hne⟩
  have e : exp (2 * π * b * ((2 * π * (b : ℂ))⁻¹ * u + b / 2 * I)) = exp (π * I * ħ) * exp u := by
    rw [← exp_add, ← hbb]; congr 1; field_simp; ring
  rw [show (2 * π * (b : ℂ))⁻¹ * u + b / 2 * I - b / 2 * I = u / (2 * π * b) by ring,
    show (2 * π * (b : ℂ))⁻¹ * u + b / 2 * I + b / 2 * I =
      (u + 2 * π * I * ħ) / (2 * π * b) by rw [← hbb]; field_simp; ring, e] at hu
  rw [e] at hne
  simp only [fockGoncharovPhi, ← hb']
  rw [hu, mul_inv]
  field_simp

/-- (B5) The difference equation in the step `2πi`. -/
theorem fockGoncharovPhi_add_two_pi_I (hħ : 0 < ħ) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, fockGoncharovPhi ħ (u + 2 * π * I) =
      fockGoncharovPhi ħ u * (1 + exp (π * I * (ħ : ℂ)⁻¹) * exp (u / ħ)) := by
  have h0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  filter_upwards [eventually_affine (ħ : ℂ)⁻¹ 0 (inv_ne_zero h0)
    (fockGoncharovPhi_add_two_pi_I_mul (inv_pos.2 hħ)) z] with u hu
  rw [ofReal_inv, add_zero, show (ħ : ℂ)⁻¹ * u + 2 * π * I * (ħ : ℂ)⁻¹ =
    (u + 2 * π * I) / ħ by ring, show (ħ : ℂ)⁻¹ * u = u / ħ by ring,
    fockGoncharovPhi_inv hħ, fockGoncharovPhi_inv hħ] at hu
  exact hu

/-- The points of (B7) in the variable of `Φ_b`. -/
theorem point_scale (hħ : 0 < ħ) (m n : ℕ) :
    π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)) / (2 * π * Real.sqrt ħ) =
      (((n : ℝ) + 1 / 2) * Real.sqrt ħ + ((m : ℝ) + 1 / 2) / Real.sqrt ħ : ℝ) * I := by
  have := scale_ne_zero hħ
  have : (Real.sqrt ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← sqrt_mul_sqrt hħ]
  push_cast
  field_simp
  ring

/-- (B7) The value `0` is taken exactly at the zeros and, as the default, at the poles. -/
theorem fockGoncharovPhi_eq_zero_iff (hħ : 0 < ħ) (z : ℂ) :
    fockGoncharovPhi ħ z = 0 ↔ ∃ m n : ℕ,
      z = π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)) ∨
      z = -(π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ))) := by
  rw [fockGoncharovPhi, inv_eq_zero,
    QuantumDilogarithm.faddeevPhi_eq_zero_iff (Real.sqrt_pos.2 hħ), exists_comm]
  simp only [← point_scale hħ, ← neg_div, div_left_inj' (scale_ne_zero hħ)]

/-- (B7) Above the axis it has zeros at these points. -/
theorem tendsto_fockGoncharovPhi_zero (hħ : 0 < ħ) (m n : ℕ) :
    Tendsto (fockGoncharovPhi ħ)
      (𝓝 (π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)))) (𝓝 0) := by
  have h := tendsto_inv_zero (Real.sqrt_pos.2 hħ) n m
  rw [← point_scale hħ m n] at h
  exact h.comp ((by fun_prop : Continuous fun u : ℂ => u / (2 * π * Real.sqrt ħ)).tendsto _)

/-- (B7) Below the axis it has poles at the opposite points. -/
theorem tendsto_fockGoncharovPhi_pole (hħ : 0 < ħ) (m n : ℕ) :
    Tendsto (fun u => ‖fockGoncharovPhi ħ u‖)
      (𝓝[≠] (-(π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ))))) atTop := by
  have hb := Real.sqrt_pos.2 hħ
  have h := QuantumDilogarithm.tendsto_zero hb n m
  rw [← point_scale hħ m n, ← neg_div] at h
  set z := -(π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)))
  have ht : Tendsto (fun u => faddeevPhi (Real.sqrt ħ) (u / (2 * π * Real.sqrt ħ))) (𝓝[≠] z)
      (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(h.comp ((by fun_prop : Continuous fun u : ℂ =>
      u / (2 * π * Real.sqrt ħ)).tendsto _)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [eventually_affine (2 * π * (Real.sqrt ħ : ℂ))⁻¹ 0
        (inv_ne_zero (scale_ne_zero hħ)) (QuantumDilogarithm.eventually_ne_zero hb) z] with u hu
      simpa [div_eq_inv_mul] using hu⟩
  exact tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp ht)

/-- (B7) For irrational `ħ` the zeros are simple. -/
theorem simple_zero (hħ : 0 < ħ) (hirr : Irrational ħ) (m n : ℕ) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fockGoncharovPhi ħ) d
      (π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ))) := by
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_pole (Real.sqrt_pos.2 hħ)
    (by rwa [Real.sq_sqrt hħ.le]) n m
  rw [← point_scale hħ m n] at hd
  refine ⟨d * (1 / (2 * π * Real.sqrt ħ)), mul_ne_zero hd0 (one_div_ne_zero (scale_ne_zero hħ)), ?_⟩
  exact hd.comp (π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)))
    (h := fun u : ℂ => u / (2 * π * Real.sqrt ħ)) ((hasDerivAt_id _).div_const _)

/-- (B7) For irrational `ħ` the poles are simple. -/
theorem simple_pole (hħ : 0 < ħ) (hirr : Irrational ħ) (m n : ℕ) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun u => (fockGoncharovPhi ħ u)⁻¹) d
      (-(π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ)))) := by
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_zero (Real.sqrt_pos.2 hħ)
    (by rwa [Real.sq_sqrt hħ.le]) n m
  rw [← point_scale hħ m n, ← neg_div] at hd
  refine ⟨d * (1 / (2 * π * Real.sqrt ħ)), mul_ne_zero hd0 (one_div_ne_zero (scale_ne_zero hħ)), ?_⟩
  exact (hd.comp (-(π * I * ((2 * m + 1 : ℕ) + (2 * n + 1 : ℕ) * (ħ : ℂ))))
    (h := fun u : ℂ => u / (2 * π * Real.sqrt ħ))
    ((hasDerivAt_id _).div_const _)).congr_of_eventuallyEq
    (.of_forall fun u => by simp [fockGoncharovPhi])

/-- (B8) The splitting of the parameter, with either sign, as meromorphic functions. -/
theorem fockGoncharovPhi_split (hħ : 0 < ħ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, fockGoncharovPhi ħ u =
      fockGoncharovPhi (ħ + 1) (u + σ * π * I) *
        fockGoncharovPhi ((ħ + 1) / ħ) (u / ħ - σ * π * I) := by
  have h1 : 0 < ħ + 1 := by linarith
  have h2 : 0 < (ħ + 1) / ħ := div_pos h1 hħ
  refine eventually_eq (meromorphicAt_fockGoncharovPhi hħ) (fun w => MeromorphicAt.fun_mul
    (by simpa using meromorphicAt_fockGoncharovPhi_affine h1 1 (σ * π * I) w)
    (by simpa [sub_eq_add_neg, div_eq_inv_mul] using
      meromorphicAt_fockGoncharovPhi_affine h2 (ħ : ℂ)⁻¹ (-(σ * π * I)) w))
    (z₁ := 0) (frequently_of_real fun x => ?_) z
  set b := Real.sqrt ħ with hb'
  set b₁ := Real.sqrt (ħ + 1) with hb₁'
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hb₁ : 0 < b₁ := Real.sqrt_pos.2 h1
  have e2 : Real.sqrt ((ħ + 1) / ħ) = b₁ / b := Real.sqrt_div h1.le _
  have hx : |((x : ℂ) / (2 * π * b)).im| < (b + b⁻¹) / 2 :=
    abs_im_scale_lt hħ (by rw [ofReal_im, abs_zero]; positivity)
  simp only [fockGoncharovPhi, ← hb', ← hb₁', e2]
  rw [← mul_inv]
  rw [faddeevPhi_split hb hb₁ (by rw [Real.sq_sqrt h1.le, Real.sq_sqrt hħ.le]) hσ hx]
  have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb₁.ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hbb : (ħ : ℂ) = b * b := (sqrt_mul_sqrt hħ).symm
  congr 3 <;> try rw [hbb]
  all_goals (push_cast; field_simp)

/-- (B9) for `r = 1`: the product over `s` shifts by multiples of `2πiħ/s`. -/
theorem prod_fockGoncharovPhi_mul (hħ : 0 < ħ) {s : ℕ} (hs : 0 < s) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, ∏ k ∈ Finset.range s,
      fockGoncharovPhi ħ (u + 2 * π * I * ħ / s * (k - ((s : ℂ) - 1) / 2)) =
      fockGoncharovPhi (ħ / s) u := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  refine eventually_eq (fun w => MeromorphicAt.fun_prod fun k _ => by
      simpa using meromorphicAt_fockGoncharovPhi_affine hħ 1
        (2 * π * I * ħ / s * (k - ((s : ℂ) - 1) / 2)) w)
    (meromorphicAt_fockGoncharovPhi (div_pos hħ hs')) (z₁ := 0) (frequently_of_real fun x => ?_) z
  set b := Real.sqrt ħ with hb'
  set r := Real.sqrt s with hr'
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hr : 0 < r := Real.sqrt_pos.2 hs'
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hrr : (r : ℂ) * r = s := by exact_mod_cast Real.mul_self_sqrt hs'.le
  have hx : |((x : ℂ) / (2 * π * b)).im| + b * (s - 1) / (2 * s) <
      StateIntegral.phiHalfWidth b := by
    rw [show (x : ℂ) / (2 * π * b) = ((x / (2 * π * b) : ℝ) : ℂ) by push_cast; rfl, ofReal_im,
      abs_zero, zero_add, StateIntegral.phiHalfWidth, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_pos hs' (inv_pos.2 hb), mul_pos hs' hb]
  simp only [fockGoncharovPhi, Real.sqrt_div hħ.le, ← hb', ← hr', Finset.prod_inv_distrib]
  rw [show (x : ℂ) / (2 * π * ((b / r : ℝ) : ℂ)) = (r : ℂ) * ((x : ℂ) / (2 * π * b)) by
    push_cast; field_simp, ← StateIntegral.prod_faddeevPhi_shift hb hs hx]
  refine congrArg Inv.inv (Finset.prod_congr rfl fun k _ => congrArg _ ?_)
  rw [← sqrt_mul_sqrt hħ, ← hb']
  push_cast
  field_simp
  ring

/-- (B9) for `s = 1`: the product over `r` shifts by multiples of `2πi/r`. -/
theorem prod_fockGoncharovPhi (hħ : 0 < ħ) {r : ℕ} (hr : 0 < r) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, ∏ k ∈ Finset.range r,
      fockGoncharovPhi ħ (u + 2 * π * I / r * (k - ((r : ℂ) - 1) / 2)) =
      fockGoncharovPhi (r * ħ) (r * u) := by
  have h0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  filter_upwards [eventually_affine (ħ : ℂ)⁻¹ 0 (inv_ne_zero h0)
    (prod_fockGoncharovPhi_mul (inv_pos.2 hħ) hr) z] with u hu
  have e : ∀ k : ℕ, (ħ : ℂ)⁻¹ * u + 2 * π * I * ((ħ⁻¹ : ℝ) : ℂ) / r * (k - ((r : ℂ) - 1) / 2) =
      (u + 2 * π * I / r * (k - ((r : ℂ) - 1) / 2)) / ħ := fun k => by push_cast; ring
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  simp only [add_zero, e, fockGoncharovPhi_inv hħ] at hu
  rw [hu, ← fockGoncharovPhi_inv (mul_pos hr' hħ) ((r : ℂ) * u), mul_inv, mul_comm (r : ℝ)⁻¹,
    ← div_eq_mul_inv]
  congr 1
  push_cast
  field_simp

/-- (B9) The product over both kinds of shifts. -/
theorem prod_prod_fockGoncharovPhi (hħ : 0 < ħ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, ∏ l ∈ Finset.range r, ∏ m ∈ Finset.range s,
      fockGoncharovPhi ħ (u + 2 * π * I / r * (l - ((r : ℂ) - 1) / 2) +
        2 * π * I * ħ / s * (m - ((s : ℂ) - 1) / 2)) =
      fockGoncharovPhi ((r : ℝ) / s * ħ) (r * u) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hall : ∀ᶠ u in 𝓝[≠] z, ∀ l ∈ Finset.range r, ∏ m ∈ Finset.range s,
      fockGoncharovPhi ħ (u + 2 * π * I / r * (l - ((r : ℂ) - 1) / 2) +
        2 * π * I * ħ / s * (m - ((s : ℂ) - 1) / 2)) =
      fockGoncharovPhi (ħ / s) (u + 2 * π * I / r * (l - ((r : ℂ) - 1) / 2)) := by
    refine (Finset.eventually_all _).2 fun l _ => ?_
    filter_upwards [eventually_affine 1 (2 * π * I / r * (l - ((r : ℂ) - 1) / 2)) one_ne_zero
      (prod_fockGoncharovPhi_mul hħ hs) z] with u hu
    simpa only [one_mul] using hu
  filter_upwards [hall, prod_fockGoncharovPhi (div_pos hħ hs') hr z] with u hu hu'
  rw [Finset.prod_congr rfl hu, hu', show (r : ℝ) * (ħ / s) = (r : ℝ) / s * ħ by ring]

/-- A value off the axis: it is neither `0` nor of modulus one. -/
theorem norm_fockGoncharovPhi_one_pi_I :
    fockGoncharovPhi 1 (π * I) ≠ 0 ∧ 1 < ‖fockGoncharovPhi 1 (π * I)‖ := by
  have h : fockGoncharovPhi 1 (π * I) = (faddeevPhi 1 (((1 / 2 : ℝ) : ℂ) * I))⁻¹ := by
    rw [fockGoncharovPhi, Real.sqrt_one]
    congr 2
    push_cast
    field_simp
  have hne : faddeevPhi 1 (((1 / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    StateIntegral.faddeevPhi_ne_zero one_pos (by norm_num)
  refine ⟨by rw [h]; exact inv_ne_zero hne, ?_⟩
  rw [h, norm_inv, one_lt_inv₀ (norm_pos_iff.2 hne)]
  exact StateIntegral.DilogarithmSanity.norm_faddeevPhi_one_half

end FurtherTheory.FockGoncharovPhiSanity

end
