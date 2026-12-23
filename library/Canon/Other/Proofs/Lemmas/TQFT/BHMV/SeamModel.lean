import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.PantsCharts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A seam in the plane without `-1` and `1`

The ray of the real axis from `1` (or `-1`) to infinity is the axis of a strip in the half plane
beyond that point. Near the finite end the strip is a sector of polar coordinates about it; towards
infinity it narrows to a sector of half the opening.

## Main definitions

* `Canon.seamStripPoint`: the strip.

## Main results

* `Canon.image_seamStripPoint_axis`: its axis;
* `Canon.cos_lt_abs_sin_of_slitEnd_mem`: the angles at which it meets small circles about the
  ends.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff Real

namespace Canon

/-- The distance of a strip from its finite end, as a function of the first coordinate. -/
def seamRadius (δ X : ℝ) : ℝ :=
  δ * ((√(1 + Real.exp (-X) ^ 2))⁻¹ * Real.exp (-X)) + Real.smoothTransition (-X) * -X

/-- The opening of a strip, as a function of the first coordinate. -/
def seamOpening (X : ℝ) : ℝ := 1 - Real.smoothTransition (-X) / 2

/-- The angle of a point of a strip about its finite end. -/
def seamAngle (σ : ℝ) (q : ℝ × ℝ) : ℝ := σ * (seamOpening q.1 * Real.arctan q.2)

/-- The strip beyond the end `ε = ±1` of the plane without `-1` and `1`. -/
def seamStripPoint (δ ε σ : ℝ) (q : ℝ × ℝ) : ℂ :=
  ε * (1 + Complex.exp ((Real.log (seamRadius δ q.1) : ℝ) + (seamAngle σ q : ℝ) * Complex.I))

variable {δ ε σ : ℝ}

/-- The smooth transition times its argument is nonnegative. -/
lemma smoothTransition_mul_self_nonneg (u : ℝ) : 0 ≤ Real.smoothTransition u * u := by
  rcases le_or_gt u 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · exact mul_nonneg (Real.smoothTransition.nonneg u) h.le

/-- Radii are positive. -/
lemma seamRadius_pos (hδ : 0 < δ) (X : ℝ) : 0 < seamRadius δ X :=
  add_pos_of_pos_of_nonneg (mul_pos hδ (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
    (Real.exp_pos _))) (smoothTransition_mul_self_nonneg _)

/-- The radius is smooth. -/
lemma contDiff_seamRadius (δ : ℝ) : ContDiff ℝ ∞ (seamRadius δ) :=
  (contDiff_const.mul (contDiff_discHeight.comp (Real.contDiff_exp.comp contDiff_neg))).add
    ((Real.smoothTransition.contDiff.comp contDiff_neg).mul contDiff_neg)

/-- The opening is smooth. -/
lemma contDiff_seamOpening : ContDiff ℝ ∞ seamOpening :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_neg).div_const 2)

/-- The opening is between a half and one. -/
lemma seamOpening_mem (X : ℝ) : seamOpening X ∈ Icc (1 / 2 : ℝ) 1 := by
  constructor <;> unfold seamOpening <;>
    linarith [Real.smoothTransition.nonneg (-X), Real.smoothTransition.le_one (-X)]

/-- Beyond the finite end the radius is a squeezed height of the disc chart. -/
lemma seamRadius_of_nonneg {X : ℝ} (hX : 0 ≤ X) :
    seamRadius δ X = δ * ((√(1 + Real.exp (-X) ^ 2))⁻¹ * Real.exp (-X)) := by
  simp [seamRadius, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hX)]

/-- The radius decreases. -/
lemma deriv_seamRadius_neg (hδ : 0 < δ) (X : ℝ) : deriv (seamRadius δ) X < 0 := by
  have hφ : Monotone fun u => Real.smoothTransition u * u := by
    intro a c hac
    rcases le_or_gt c 0 with h | h
    · simp [Real.smoothTransition.zero_of_nonpos h,
        Real.smoothTransition.zero_of_nonpos (hac.trans h)]
    rcases le_or_gt a 0 with ha | ha
    · simpa [Real.smoothTransition.zero_of_nonpos ha] using smoothTransition_mul_self_nonneg c
    · exact mul_le_mul (Real.smoothTransition.monotone hac) hac ha.le
        (Real.smoothTransition.nonneg c)
  have h1 := ((hasDerivAt_discHeight _).comp X ((hasDerivAt_neg X).exp)).const_mul δ
  have h2 : HasDerivAt (fun Y => Real.smoothTransition (-Y) * -Y)
      (deriv (fun u => Real.smoothTransition u * u) (-X) * -1) X :=
    (((Real.smoothTransition.contDiff (n := 1)).mul contDiff_id).differentiable one_ne_zero
      (-X)).hasDerivAt.comp X (hasDerivAt_neg X)
  rw [HasDerivAt.deriv (f := seamRadius δ) (h1.fun_add h2)]
  have hpos : 0 < δ * ((√(1 + Real.exp (-X) ^ 2) ^ 3)⁻¹ * Real.exp (-X)) := by positivity
  have := hφ.deriv_nonneg (x := -X)
  linarith

/-- The radius is strictly decreasing. -/
lemma strictAnti_seamRadius (hδ : 0 < δ) : StrictAnti (seamRadius δ) :=
  strictAnti_of_deriv_neg (deriv_seamRadius_neg hδ)

/-- Every positive number is a radius. -/
lemma exists_seamRadius_eq (hδ : 0 < δ) {y : ℝ} (hy : 0 < y) : ∃ X, seamRadius δ X = y := by
  obtain ⟨a, ha, ha'⟩ : ∃ a, a ≤ -1 ∧ y ≤ seamRadius δ a := ⟨-(y + 1), by linarith, by
    have h : 0 < δ * ((√(1 + Real.exp (y + 1) ^ 2))⁻¹ * Real.exp (y + 1)) := by positivity
    simp only [seamRadius, neg_neg, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y + 1)]
    linarith⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c, 0 ≤ c ∧ seamRadius δ c ≤ y := by
    refine ⟨max 0 (-Real.log (y / δ)), le_max_left _ _, ?_⟩
    rw [seamRadius_of_nonneg (le_max_left _ _)]
    have h1 : ∀ {s : ℝ}, 0 < s → (√(1 + s ^ 2))⁻¹ * s ≤ s := fun hs => mul_le_of_le_one_left hs.le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith)))
    have h2 : Real.exp (-max 0 (-Real.log (y / δ))) ≤ y / δ :=
      (Real.exp_le_exp.2 (by linarith [le_max_right 0 (-Real.log (y / δ))])).trans
        (Real.exp_log (div_pos hy hδ)).le
    calc _ ≤ δ * (y / δ) := mul_le_mul_of_nonneg_left ((h1 (Real.exp_pos _)).trans h2) hδ.le
      _ = y := mul_div_cancel₀ _ hδ.ne'
  obtain ⟨X, -, hX⟩ := intermediate_value_Icc' (ha.trans (by linarith : (-1 : ℝ) ≤ c))
    (contDiff_seamRadius δ).continuous.continuousOn ⟨hc', ha'⟩
  exact ⟨X, hX⟩

/-- A large radius is reached only where the opening is halved. -/
lemma seamOpening_of_lt_seamRadius (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {X : ℝ}
    (h : 5 / 4 < seamRadius δ X) : seamOpening X = 1 / 2 := by
  have hX : X < -1 := by
    by_contra hX
    have h1 := (strictAnti_seamRadius hδ).antitone (not_lt.1 hX)
    have h2 : δ * ((√(1 + Real.exp 1 ^ 2))⁻¹ * Real.exp 1) ≤ δ :=
      mul_le_of_le_one_right hδ.le (discHeight_lt_one _).le
    simp only [seamRadius, neg_neg, Real.smoothTransition.one_of_one_le le_rfl] at h h1
    linarith
  rw [seamOpening, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The angles of a strip are within its opening. -/
lemma abs_seamAngle_lt (hσ : σ = 1 ∨ σ = -1) (q : ℝ × ℝ) :
    |seamAngle σ q| < seamOpening q.1 * (π / 2) := by
  have h := seamOpening_mem q.1
  have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [seamAngle, abs_mul, h1, one_mul, abs_mul, abs_of_pos (by linarith [h.1])]
  exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _,
    Real.arctan_lt_pi_div_two _⟩) (by linarith [h.1])

/-- The angles of a strip are acute. -/
lemma cos_seamAngle_pos (hσ : σ = 1 ∨ σ = -1) (q : ℝ × ℝ) : 0 < Real.cos (seamAngle σ q) := by
  refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ((abs_seamAngle_lt hσ q).trans_le ?_))
  exact mul_le_of_le_one_left (by positivity) (seamOpening_mem _).2

/-- A point of a strip in polar coordinates about its finite end. -/
lemma seamStripPoint_eq (hδ : 0 < δ) (q : ℝ × ℝ) : seamStripPoint δ ε σ q =
    ε * (1 + seamRadius δ q.1 * Complex.exp ((seamAngle σ q : ℝ) * Complex.I)) := by
  rw [seamStripPoint, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (seamRadius_pos hδ _)]

/-- The real part of a point of a strip. -/
lemma re_seamStripPoint (hδ : 0 < δ) (q : ℝ × ℝ) :
    (seamStripPoint δ ε σ q).re = ε * (1 + seamRadius δ q.1 * Real.cos (seamAngle σ q)) := by
  simp [seamStripPoint_eq hδ, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a point of a strip. -/
lemma im_seamStripPoint (hδ : 0 < δ) (q : ℝ × ℝ) :
    (seamStripPoint δ ε σ q).im = ε * (seamRadius δ q.1 * Real.sin (seamAngle σ q)) := by
  simp [seamStripPoint_eq hδ, Complex.exp_ofReal_mul_I_im]

/-- The strip lies beyond its finite end. -/
lemma one_lt_re_seamStripPoint (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1)
    (q : ℝ × ℝ) :
    1 < ε * (seamStripPoint δ ε σ q).re := by
  have h := mul_pos (seamRadius_pos hδ q.1) (cos_seamAngle_pos hσ q)
  rw [re_seamStripPoint hδ]
  rcases hε with rfl | rfl <;> linarith

/-- The strip is injective. -/
lemma injective_seamStripPoint (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1) :
    Injective (seamStripPoint δ ε σ) := by
  intro p q h
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hb : ∀ q, -π < seamAngle σ q ∧ seamAngle σ q ≤ π := fun q => by
    have := abs_lt.1 ((abs_seamAngle_lt hσ q).trans_le
      (mul_le_of_le_one_left (by positivity) (seamOpening_mem _).2))
    constructor <;> linarith [Real.pi_pos]
  have h1 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using (hb p).1)
    (by simpa using (hb p).2) (by simpa using (hb q).1) (by simpa using (hb q).2)
    (add_left_cancel (mul_left_cancel₀ hε0 h))
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have hp : p.1 = q.1 := (strictAnti_seamRadius hδ).injective
    (Real.log_injOn_pos (seamRadius_pos hδ _) (seamRadius_pos hδ _) hre)
  refine Prod.ext hp (Real.arctan_injective ?_)
  rw [seamAngle, seamAngle, hp] at him
  rcases hσ with rfl | rfl <;> simpa [(lt_of_lt_of_le one_half_pos (seamOpening_mem q.1).1).ne']
    using him

/-- The strip is smooth. -/
lemma contDiff_seamStripPoint (hδ : 0 < δ) (ε σ : ℝ) : ContDiff ℝ ∞ (seamStripPoint δ ε σ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.log (seamRadius δ q.1) :=
    ((contDiff_seamRadius δ).comp contDiff_fst).log fun q => (seamRadius_pos hδ _).ne'
  have h2 : ContDiff ℝ ∞ (seamAngle σ) :=
    contDiff_const.mul ((contDiff_seamOpening.comp contDiff_fst).mul
      (Real.contDiff_arctan.comp contDiff_snd))
  exact contDiff_const.mul (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).cexp)

/-- The strip has bijective differential. -/
lemma bijective_fderiv_seamStripPoint (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1)
    (q : ℝ × ℝ) : Bijective (fderiv ℝ (seamStripPoint δ ε σ) q) := by
  have h1 := (((contDiff_seamRadius δ).differentiable (by simp) q.1).hasDerivAt.log
    (seamRadius_pos hδ _).ne').comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h2 := (((contDiff_seamOpening.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul
    ((Real.hasDerivAt_arctan q.2).comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))).const_mul σ
  have h := ((((Complex.ofRealCLM.hasFDerivAt).comp q h1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp q h2).mul_const Complex.I)).cexp.const_add 1).const_mul
    (ε : ℂ)
  have hfd := h.fderiv
  refine (fun hi : Injective (fderiv ℝ (seamStripPoint δ ε σ) q) => ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ (seamStripPoint δ ε σ) q).toLinearMap)).1 hi⟩) ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [show fderiv ℝ (seamStripPoint δ ε σ) q = _ from hfd] at hv
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
    smul_eq_mul, mul_eq_zero, hε0, Complex.exp_ne_zero, false_or] at hv
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, zero_mul,
    one_mul, mul_zero, sub_zero, add_zero, zero_add, mul_eq_zero, div_eq_zero_iff,
    (deriv_seamRadius_neg hδ q.1).ne, (seamRadius_pos hδ q.1).ne', or_self, false_or] at hre him
  refine Prod.ext hre ?_
  have hc := (lt_of_lt_of_le one_half_pos (seamOpening_mem q.1).1).ne'
  rcases hσ with rfl | rfl <;>
    simpa [hre, hc, (by positivity : (1 : ℝ) + q.2 ^ 2 ≠ 0)] using him

/-- The axis of the strip is the ray from its finite end to infinity. -/
theorem image_seamStripPoint_axis (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1) :
    seamStripPoint δ ε σ '' (univ ×ˢ {0}) = {z : ℂ | z.im = 0 ∧ 1 < ε * z.re} := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨⟨X, Y⟩, ⟨-, rfl : Y = 0⟩, rfl⟩
    exact ⟨by simp [im_seamStripPoint hδ, seamAngle], one_lt_re_seamStripPoint hδ hε hσ _⟩
  · obtain ⟨X, hX⟩ := exists_seamRadius_eq hδ (show 0 < ε * z.re - 1 by linarith [hz.2])
    refine ⟨(X, 0), ⟨trivial, rfl⟩, Complex.ext ?_ ?_⟩
    · rcases hε with rfl | rfl <;> simp [re_seamStripPoint hδ, seamAngle, hX]
    · simp [im_seamStripPoint hδ, seamAngle, hz.1]

/-- Far out the strip is in the double sector about the real axis. -/
theorem abs_im_seamStripPoint_lt (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hε : ε = 1 ∨ ε = -1)
    (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ} (h : 9 / 4 < ‖seamStripPoint δ ε σ q‖) :
    |(seamStripPoint δ ε σ q).im| < |(seamStripPoint δ ε σ q).re| := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hR := seamRadius_pos hδ q.1
  have h5 : 5 / 4 < seamRadius δ q.1 := by
    have h' := h
    rw [seamStripPoint_eq hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, hε1, one_mul] at h'
    have h'' := norm_add_le (1 : ℂ)
      (seamRadius δ q.1 * Complex.exp ((seamAngle σ q : ℝ) * Complex.I))
    rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_one] at h''
    linarith
  have hθ := abs_seamAngle_lt hσ q
  rw [seamOpening_of_lt_seamRadius hδ hδ4 h5, show (1 : ℝ) / 2 * (π / 2) = π / 4 by ring] at hθ
  have hc := cos_seamAngle_pos hσ q
  have hcs : |Real.sin (seamAngle σ q)| < Real.cos (seamAngle σ q) := by
    refine abs_lt_of_sq_lt_sq ?_ hc.le
    have h2 : 0 < Real.cos (2 * seamAngle σ q) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.1 hθ).1], by linarith [(abs_lt.1 hθ).2]⟩
    rw [Real.cos_two_mul'] at h2
    linarith
  rw [re_seamStripPoint hδ, im_seamStripPoint hδ, abs_mul, abs_mul ε, hε1, one_mul, one_mul,
    abs_mul,
    abs_of_pos hR, abs_of_pos (add_pos one_pos (mul_pos hR hc))]
  nlinarith

/-- An angle with cosine below the absolute sine is away from full turns. -/
lemma fract_mem_of_cos_lt {t : ℝ} (h : Real.cos (2 * π * t) < |Real.sin (2 * π * t)|) :
    Int.fract t ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  by_contra hne
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - m| ≤ 1 / 8 := by
    have h1 := Int.fract_nonneg t
    have h2 := Int.fract_lt_one t
    have h3 := Int.fract_add_floor t
    rcases not_and_or.1 hne with h' | h'
    · exact ⟨⌊t⌋, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨⌊t⌋ + 1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  have hx : 2 * π * t - m * (2 * π) = 2 * π * (t - m) := by ring
  rw [← Real.cos_sub_int_mul_two_pi _ m, ← Real.sin_sub_int_mul_two_pi _ m, hx] at h
  have hb := abs_le.1 hm
  have h1 : 0 ≤ Real.cos (2 * π * (t - m)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2 : 0 ≤ Real.cos (2 * (2 * π * (t - m))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [Real.cos_two_mul'] at h2
  exact h.not_ge (abs_le_of_sq_le_sq (by linarith) h1)

section Ends

variable {r x : ℝ} {k : Fin 2} {l : Fin 3}

/-- The real parts of the polar coordinates at the three ends. -/
lemma re_slitEnd (r x : ℝ) (l : Fin 3) : (Complex.slitEnd l r x).re =
    ![-1 + r * Real.cos (2 * π * x), 1 - r * Real.cos (2 * π * x),
      -(r⁻¹ * Real.sin (2 * π * x))] l := by
  fin_cases l <;> simp [Complex.slitEnd, -Complex.ofReal_mul, -Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [show 2 * π * (x + 4⁻¹) = 2 * π * x + π / 2 by ring, Real.cos_add_pi_div_two, mul_neg]

/-- The imaginary parts of the polar coordinates at the three ends. -/
lemma im_slitEnd (r x : ℝ) (l : Fin 3) : (Complex.slitEnd l r x).im =
    ![r * Real.sin (2 * π * x), -(r * Real.sin (2 * π * x)),
      r⁻¹ * Real.cos (2 * π * x)] l := by
  fin_cases l <;> simp [Complex.slitEnd, -Complex.ofReal_mul, -Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [show 2 * π * (x + 4⁻¹) = 2 * π * x + π / 2 by ring, Real.sin_add_pi_div_two]
  simp

/-- The finite ends are `-1` and `1`. -/
lemma seamEnd_eq (k : Fin 2) :
    (![-1, 1] k : ℝ) = 1 ∨ (![-1, 1] k : ℝ) = -1 := by
  fin_cases k <;> simp

/-- A circle about an end reaches beyond `1` on the side `k` only about that end, at negative
cosines, or about infinity. -/
lemma eq_castSucc_or_eq_two (hr : 0 < r) (hr1 : r < 1)
    (h : 1 < ![-1, 1] k * (Complex.slitEnd l r x).re) :
    (l = k.castSucc ∧ Real.cos (2 * π * x) < 0) ∨ l = 2 := by
  have hc := Real.cos_le_one (2 * π * x)
  have hc' := Real.neg_one_le_cos (2 * π * x)
  rw [re_slitEnd] at h
  fin_cases k <;> fin_cases l <;> simp at h ⊢ <;> nlinarith

/-- Small circles about the ends meet the strip at angles with cosine below the absolute sine. -/
theorem cos_lt_abs_sin_of_slitEnd_mem (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hσ : σ = 1 ∨ σ = -1)
    (hr : 0 < r) (hrδ : r < δ)
    (h : Complex.slitEnd l r x ∈ range (seamStripPoint δ (![-1, 1] k) σ)) :
    Real.cos (2 * π * x) < |Real.sin (2 * π * x)| := by
  obtain ⟨q, hq⟩ := h
  have h1 := one_lt_re_seamStripPoint hδ (seamEnd_eq k) hσ q
  rw [hq] at h1
  rcases eq_castSucc_or_eq_two hr (by linarith) h1 with ⟨-, hc⟩ | rfl
  · exact hc.trans_le (abs_nonneg _)
  have hi : (4 : ℝ) < r⁻¹ := lt_inv_of_lt_inv₀ hr (by norm_num; linarith)
  have h2 := abs_im_seamStripPoint_lt hδ hδ4 (seamEnd_eq k) hσ (q := q) <| by
    rw [hq]
    show 9 / 4 < ‖(r⁻¹ : ℝ) * Complex.exp ((2 * π * (x + 1 / 4) : ℝ) * Complex.I)‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    linarith
  rw [hq] at h2
  simp [re_slitEnd, im_slitEnd, abs_mul, abs_of_pos hr] at h2
  exact (le_abs_self _).trans_lt (lt_of_mul_lt_mul_left h2 (inv_nonneg.2 hr.le))

/-- Whether a point of a small circle about an end is on the axis depends only on the angle. -/
theorem slitEnd_mem_axis {r' : ℝ} (hr : 0 < r) (hr1 : r < 1) (hr' : 0 < r') (hr'1 : r' < 1)
    (h : Complex.slitEnd l r x ∈ {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}) :
    Complex.slitEnd l r' x ∈ {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re} := by
  obtain ⟨him, hre⟩ := h
  have hsc := Real.sin_sq_add_cos_sq (2 * π * x)
  have hi : 1 < r'⁻¹ := (one_lt_inv₀ hr').2 hr'1
  rcases eq_castSucc_or_eq_two hr hr1 hre with ⟨rfl, hc⟩ | rfl
  · have hm := mul_neg_of_pos_of_neg hr' hc
    fin_cases k <;> simp [re_slitEnd, im_slitEnd, hr.ne'] at him hre hm ⊢ <;>
      exact ⟨Or.inr him, by linarith⟩
  · have hc : Real.cos (2 * π * x) = 0 := by simpa [im_slitEnd, hr.ne'] using him
    rw [hc] at hsc
    have hs : Real.sin (2 * π * x) = 1 ∨ Real.sin (2 * π * x) = -1 :=
      mul_self_eq_one_iff.1 (by linarith)
    refine ⟨by simp [im_slitEnd, hc], ?_⟩
    fin_cases k <;> simp [re_slitEnd] at hre ⊢ <;> rcases hs with hs | hs <;>
      rw [hs] at hre ⊢ <;> nlinarith [inv_pos.2 hr]

/-- Near the finite end the strip is a sector of the polar coordinates there. -/
theorem slitEnd_seamAngle (hδ : 0 < δ) {X : ℝ} (hX : 0 ≤ X) (Y : ℝ) :
    Complex.slitEnd k.castSucc (δ * ((√(1 + Real.exp (-X) ^ 2))⁻¹ * Real.exp (-X)))
      (1 / 2 + σ * Real.arctan Y / (2 * π)) = seamStripPoint δ (![-1, 1] k) σ (X, Y) := by
  have hA : seamAngle σ (X, Y) = σ * Real.arctan Y := by
    simp [seamAngle, seamOpening, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hX)]
  have he : Complex.exp ((2 * π * (1 / 2 + σ * Real.arctan Y / (2 * π)) : ℝ) * Complex.I) =
      -Complex.exp ((σ * Real.arctan Y : ℝ) * Complex.I) := by
    rw [show 2 * π * (1 / 2 + σ * Real.arctan Y / (2 * π)) = π + σ * Real.arctan Y by field_simp,
      Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [seamStripPoint_eq hδ, hA, seamRadius_of_nonneg hX]
  fin_cases k
  · show -1 + _ = ((-1 : ℝ) : ℂ) * _
    rw [he]; push_cast; ring
  · show 1 - _ = ((1 : ℝ) : ℂ) * _
    rw [he]; push_cast; ring

end Ends

end Canon

end
