/-
Parallels of the meridians of the surface of handles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Trisection.Proofs.Flat.Tube

/-!
# Parallels of the meridians

For `|δ| < 1 / 2` the handle meets the plane `x = δ` in a circle under the hole, the parallel of
the meridian at `δ`.  Near the edge it runs in the plane `h = 0`, with `w` increasing in time.
An isotopy supported in the handle carries the meridian to its parallel.

## Main definitions

* `HandleCalculus.Flat.parallelPoint`, `HandleCalculus.Flat.parallel`: the parallels.

## Main results

* `HandleCalculus.Flat.exists_parallelPoint_eq`: they fill the handle over `x = δ` below the rim.
* `HandleCalculus.Flat.exists_isIsotopicToIdIn_parallel`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (unitLoop incl)

/-- Half the width of the hole over `x = δ`. -/
def holeHalf (δ : ℝ) : ℝ := √(1 / 4 - δ ^ 2)

/-- The level of the lower point of the rim over `x = δ`. -/
def rimLevel (δ : ℝ) : ℝ := 1 - holeHalf δ

/-- The level of the parallel at a time. -/
def parallelLevel (δ t : ℝ) : ℝ := rimLevel δ * (1 + Real.cos (2 * π * t)) / 2

/-- The factor by which the potential over `x = δ` exceeds the product of the two distances from
the ends. -/
def parallelFactor (δ t : ℝ) : ℝ :=
  (1 + holeHalf δ - parallelLevel δ t) *
    tubeFactor (δ ^ 2 + (parallelLevel δ t - 1) ^ 2 - 1 / 4)

/-- The handle coordinates of the parallel at `δ` at a time. -/
def parallelPoint (δ t : ℝ) : ℝ × ℝ × ℝ :=
  (δ, -(rimLevel δ * Real.sin (2 * π * t) * √(parallelFactor δ t) / 2),
    parallelLevel δ t - (rimLevel δ * Real.sin (2 * π * t) * √(parallelFactor δ t) / 2) ^ 2)

section
variable {δ : ℝ}

theorem sq_lt_quarter (hδ : |δ| < 1 / 2) : δ ^ 2 < 1 / 4 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg δ]

theorem holeHalf_pos (hδ : |δ| < 1 / 2) : 0 < holeHalf δ :=
  Real.sqrt_pos.2 (by linarith [sq_lt_quarter hδ])

theorem sq_holeHalf (hδ : |δ| < 1 / 2) : holeHalf δ ^ 2 = 1 / 4 - δ ^ 2 :=
  Real.sq_sqrt (by linarith [sq_lt_quarter hδ])

theorem holeHalf_le (δ : ℝ) : holeHalf δ ≤ 1 / 2 :=
  (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg δ]⟩

theorem half_le_rimLevel (δ : ℝ) : 1 / 2 ≤ rimLevel δ := by
  rw [rimLevel]
  linarith [holeHalf_le δ]

theorem rimLevel_lt_one (hδ : |δ| < 1 / 2) : rimLevel δ < 1 := by
  rw [rimLevel]
  linarith [holeHalf_pos hδ]

theorem parallelLevel_mem (δ t : ℝ) :
    parallelLevel δ t ∈ Icc 0 (rimLevel δ) := by
  have h := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
  have := half_le_rimLevel δ
  constructor <;> rw [parallelLevel] <;> nlinarith

theorem parallelFactor_pos (hδ : |δ| < 1 / 2) (t : ℝ) : 0 < parallelFactor δ t := by
  refine mul_pos ?_ (tubeFactor_pos _)
  linarith [(parallelLevel_mem δ t).2, rimLevel_lt_one hδ, holeHalf_pos hδ]

/-- The potential along the parallel. -/
theorem potential_parallelLevel (hδ : |δ| < 1 / 2) (t : ℝ) :
    potential δ (parallelLevel δ t) =
      (rimLevel δ * Real.sin (2 * π * t) / 2) ^ 2 * parallelFactor δ t := by
  obtain ⟨h0, h1⟩ := parallelLevel_mem δ t
  set y := parallelLevel δ t with hy
  set τ := δ ^ 2 + (y - 1) ^ 2 - 1 / 4
  have ha := sq_holeHalf hδ
  have hs := Real.sin_sq_add_cos_sq (2 * π * t)
  have hτ : τ = (1 - holeHalf δ - y) * (1 + holeHalf δ - y) := by
    simp only [τ]
    linear_combination (1 : ℝ) * ha
  rw [rimLevel] at h1
  have hτI : τ ∈ Icc (0 : ℝ) 4 := by
    rw [hτ]
    have := holeHalf_le δ
    have := holeHalf_pos hδ
    constructor <;> nlinarith
  have hprod : y * (1 - holeHalf δ - y) = (rimLevel δ * Real.sin (2 * π * t) / 2) ^ 2 := by
    rw [hy, parallelLevel, rimLevel]
    linear_combination (-(1 - holeHalf δ) ^ 2 / 4) * hs
  rw [potential, show holeDist δ y = 1 / 4 + τ by simp only [holeDist, τ]; ring,
    weight_quarter_add hτI, parallelFactor, ← hy, ← hprod,
    show δ ^ 2 + (y - 1) ^ 2 - 1 / 4 = τ from rfl]
  generalize tubeFactor τ = G
  rw [hτ]
  ring

theorem parallelPoint_level (δ t : ℝ) :
    (parallelPoint δ t).2.2 + (parallelPoint δ t).2.1 ^ 2 = parallelLevel δ t := by
  simp only [parallelPoint]
  ring

theorem sq_parallelPoint (hδ : |δ| < 1 / 2) (t : ℝ) :
    (parallelPoint δ t).2.1 ^ 2 = potential δ (parallelLevel δ t) := by
  rw [potential_parallelLevel hδ, show (parallelPoint δ t).2.1 =
    -(rimLevel δ * Real.sin (2 * π * t) * √(parallelFactor δ t) / 2) from rfl, neg_sq, div_pow,
    mul_pow, Real.sq_sqrt (parallelFactor_pos hδ t).le]
  ring

/-- The parallels lie on the handle. -/
theorem bump_parallelPoint (hδ : |δ| < 1 / 2) (t : ℝ) :
    bump (parallelPoint δ t).1 (parallelPoint δ t).2.1 (parallelPoint δ t).2.2 =
      (parallelPoint δ t).2.2 :=
  bump_eq_iff.2 (by rw [parallelPoint_level]; exact sq_parallelPoint hδ t)

theorem parallelPoint_mem_core (hδ : |δ| < 1 / 2) (t : ℝ) : parallelPoint δ t ∈ handleCore := by
  have hw : (parallelPoint δ t).2.1 ^ 2 ≤ parallelLevel δ t := by
    rw [sq_parallelPoint hδ, potential]
    exact mul_le_of_le_one_right (parallelLevel_mem δ t).1 (weight_le_one _)
  have hy := parallelLevel_mem δ t
  have h1 := rimLevel_lt_one hδ
  have hd := abs_lt.1 hδ
  have hh := parallelPoint_level δ t
  refine ⟨⟨by linarith [hd.1, show (parallelPoint δ t).1 = δ from rfl],
    by linarith [hd.2, show (parallelPoint δ t).1 = δ from rfl]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals nlinarith [hy.1, hy.2, sq_nonneg (parallelPoint δ t).2.1]

theorem periodic_parallelPoint (δ : ℝ) : Periodic (parallelPoint δ) 1 := fun t => by
  simp [parallelPoint, parallelFactor, parallelLevel, mul_add, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

/-- The parallels depend smoothly on their place and the time. -/
theorem contDiff_parallelPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ∀ z, |a z| < 1 / 2) :
    ContDiff ℝ ∞ fun z => parallelPoint (a z) (b z) := by
  have hh : ContDiff ℝ ∞ fun z => holeHalf (a z) :=
    (contDiff_const.sub (ha.pow 2)).sqrt fun z => (sub_pos.2 (sq_lt_quarter (hd z))).ne'
  have hc : ContDiff ℝ ∞ fun z => Real.cos (2 * π * b z) := (contDiff_const.mul hb).cos
  have hy : ContDiff ℝ ∞ fun z => parallelLevel (a z) (b z) :=
    ((contDiff_const.sub hh).mul (contDiff_const.add hc)).div_const 2
  have hk : ContDiff ℝ ∞ fun z => √(parallelFactor (a z) (b z)) :=
    (((contDiff_const.add hh).sub hy).mul (contDiff_tubeFactor.comp
      (((ha.pow 2).add ((hy.sub contDiff_const).pow 2)).sub contDiff_const))).sqrt
      fun z => (parallelFactor_pos (hd z) _).ne'
  have hW : ContDiff ℝ ∞ fun z =>
      rimLevel (a z) * Real.sin (2 * π * b z) * √(parallelFactor (a z) (b z)) / 2 :=
    (((contDiff_const.sub hh).mul (contDiff_const.mul hb).sin).mul hk).div_const 2
  exact ha.prodMk (hW.neg.prodMk (hy.sub (hW.pow 2)))

theorem deriv_parallelPoint_ne_zero (hδ : |δ| < 1 / 2) (t : ℝ) :
    deriv (parallelPoint δ) t ≠ 0 := fun h0 => by
  have hsm : ContDiff ℝ ∞ (parallelPoint δ) :=
    contDiff_parallelPoint contDiff_const contDiff_id fun _ => hδ
  obtain ⟨-, hw, hh⟩ := hasDerivAt_components ((hsm.differentiable (by simp) t).hasDerivAt)
  rw [h0] at hw hh
  have hθ : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hyd : HasDerivAt (parallelLevel δ)
      (rimLevel δ * (-Real.sin (2 * π * t) * (2 * π)) / 2) t :=
    ((hθ.cos.const_add 1).const_mul _).div_const 2
  have hy0 : HasDerivAt (parallelLevel δ) 0 t := by
    refine ((hh.fun_add (hw.fun_pow 2)).congr_deriv (by simp)).congr_of_eventuallyEq
      (.of_forall fun s => (parallelPoint_level δ s).symm)
  have hr : 0 < rimLevel δ := lt_of_lt_of_le (by norm_num) (half_le_rimLevel δ)
  have hsin : Real.sin (2 * π * t) = 0 := by
    have := hyd.unique hy0
    simpa [hr.ne', Real.pi_ne_zero] using this
  have hcos : Real.cos (2 * π * t) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hsin, h] at this
    norm_num at this
  have hk : DifferentiableAt ℝ (fun s => √(parallelFactor δ s)) t := by
    have hy : ContDiff ℝ ∞ (parallelLevel δ) :=
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id).cos)).div_const 2
    exact (((contDiff_const.sub hy).mul (contDiff_tubeFactor.comp
      ((contDiff_const.add ((hy.sub contDiff_const).pow 2)).sub contDiff_const))).sqrt
      fun s => (parallelFactor_pos hδ s).ne').differentiable (by simp) t
  have hW := ((((hθ.sin).const_mul (rimLevel δ)).fun_mul hk.hasDerivAt).div_const 2).fun_neg
  have h := hw.unique hW
  simp [hsin, hcos, hr.ne', Real.pi_ne_zero, (Real.sqrt_pos.2 (parallelFactor_pos hδ t)).ne']
    at h

theorem parallelPoint_eq_imp (hδ : |δ| < 1 / 2) {s t : ℝ}
    (h : parallelPoint δ s = parallelPoint δ t) : ∃ k : ℤ, t = s + k := by
  have hy : parallelLevel δ s = parallelLevel δ t := by
    rw [← parallelPoint_level δ s, ← parallelPoint_level δ t, h]
  have hr : 0 < rimLevel δ := lt_of_lt_of_le (by norm_num) (half_le_rimLevel δ)
  have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    simp only [parallelLevel] at hy
    nlinarith
  have hW := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  simp only [parallelPoint, parallelFactor, hy] at hW
  have hk : (0 : ℝ) < √((1 + holeHalf δ - parallelLevel δ t) *
      tubeFactor (δ ^ 2 + (parallelLevel δ t - 1) ^ 2 - 1 / 4)) :=
    Real.sqrt_pos.2 (parallelFactor_pos hδ t)
  have hs : Real.sin (2 * π * s) = Real.sin (2 * π * t) :=
    mul_left_cancel₀ hr.ne' (mul_right_cancel₀ hk.ne' (by linarith))
  refine RegularFunction.unitLoop_injective_mod (Complex.ext ?_ ?_)
  · rw [unitLoop_re, unitLoop_re, hc]
  · rw [unitLoop_im, unitLoop_im, hs]

/-- Near the edge the parallel runs in the plane. -/
theorem parallelPoint_height_eq_zero (hδ : |δ| < 1 / 2) {t : ℝ}
    (hy : parallelLevel δ t ≤ 3 / 8) : (parallelPoint δ t).2.2 = 0 := by
  have h := parallelPoint_level δ t
  rw [sq_parallelPoint hδ, potential_eq_self_of_le hy] at h
  linarith

/-- Near the edge the parallel goes from left to right. -/
theorem lt_of_parallelPoint_lt (hδ : |δ| < 1 / 2) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hys : parallelLevel δ s ≤ 3 / 8) (hyt : parallelLevel δ t ≤ 3 / 8)
    (h : (parallelPoint δ s).2.1 < (parallelPoint δ t).2.1) : s < t := by
  by_contra hle
  push Not at hle
  have hr : 0 < rimLevel δ := lt_of_lt_of_le (by norm_num) (half_le_rimLevel δ)
  have hS : ∀ r : ℝ, parallelLevel δ r ≤ 3 / 8 →
      (parallelPoint δ r).2.1 ^ 2 = parallelLevel δ r := fun r hr' => by
    rw [sq_parallelPoint hδ, potential_eq_self_of_le hr']
  have hneg : ∀ r, r ∈ Icc (0 : ℝ) (1 / 2) → (parallelPoint δ r).2.1 ≤ 0 := fun r hr' => by
    refine neg_nonpos.2 (div_nonneg (mul_nonneg (mul_nonneg hr.le
      (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)) (Real.sqrt_nonneg _)) two_pos.le)
    · exact mul_nonneg (by positivity) hr'.1
    · nlinarith [hr'.2, Real.pi_pos]
  have hpos : ∀ r, r ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ (parallelPoint δ r).2.1 := fun r hr' => by
    have hsn : Real.sin (2 * π * r) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hr'.2, Real.pi_pos])
        (by nlinarith [hr'.1, Real.pi_pos])
    exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr.le hsn) (Real.sqrt_nonneg _)) two_pos.le)
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → parallelLevel δ b ≤ parallelLevel δ a :=
    fun a b ha hab hb => by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2 * π * a by positivity)
      (show 2 * π * b ≤ π by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simp only [parallelLevel]
    nlinarith
  rcases le_total s (1 / 2) with hs' | hs'
  · have ha := hneg s ⟨hs.1.le, hs'⟩
    have hb := hneg t ⟨ht.1.le, hle.trans hs'⟩
    have := hmono t s ht.1.le hle hs'
    rw [← hS s hys, ← hS t hyt] at this
    nlinarith
  · rcases le_total t (1 / 2) with ht' | ht'
    · linarith [hneg t ⟨ht.1.le, ht'⟩, hpos s ⟨hs', hs.2.le⟩]
    · have ha := hpos s ⟨hs', hs.2.le⟩
      have hb := hpos t ⟨ht', ht.2.le⟩
      have := hmono (1 - s) (1 - t) (by linarith [hs.2]) (by linarith) (by linarith)
      have e : ∀ r, parallelLevel δ (1 - r) = parallelLevel δ r := fun r => by
        simp only [parallelLevel, mul_sub, mul_one, Real.cos_two_pi_sub]
      rw [e, e, ← hS s hys, ← hS t hyt] at this
      nlinarith

/-- Every point of the handle over `x = δ` below the rim is on the parallel. -/
theorem exists_parallelPoint_eq (hδ : |δ| < 1 / 2) {w h : ℝ} (e : bump δ w h = h)
    (hy : h + w ^ 2 < rimLevel δ) : ∃ t ∈ Ioo (0 : ℝ) 1, parallelPoint δ t = (δ, w, h) := by
  have hr : 0 < rimLevel δ := lt_of_lt_of_le (by norm_num) (half_le_rimLevel δ)
  have hP := bump_eq_iff.1 e
  have hy0 := (potential_nonneg_iff.1 (hP ▸ sq_nonneg w)).1
  set y := h + w ^ 2 with hy_def
  set c := 2 * y / rimLevel δ - 1 with hc
  have hc1 : c ∈ Ico (-1 : ℝ) 1 := by
    constructor
    · rw [hc]; linarith [show (0 : ℝ) ≤ 2 * y / rimLevel δ by positivity]
    · rw [hc, sub_lt_iff_lt_add, div_lt_iff₀ hr]; linarith
  have h2π : 0 < 2 * π := by positivity
  set θ := Real.arccos c
  have hθ : θ ∈ Ioc (0 : ℝ) π := ⟨Real.arccos_pos.2 hc1.2, Real.arccos_le_pi _⟩
  have hcos : Real.cos θ = c := Real.cos_arccos hc1.1 hc1.2.le
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
  have hlev : ∀ t, Real.cos (2 * π * t) = c → parallelLevel δ t = y := fun t ht => by
    rw [parallelLevel, ht, hc]
    field_simp
    ring
  have hm : 2 * π * (θ / (2 * π)) = θ := by field_simp
  have h01 : 0 < θ / (2 * π) ∧ θ / (2 * π) < 1 :=
    ⟨div_pos hθ.1 h2π, by rw [div_lt_one h2π]; linarith [hθ.2, Real.pi_pos]⟩
  obtain ⟨t, ht, htc, hts⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, Real.cos (2 * π * t) = c ∧
      ((parallelPoint δ t).2.1 = w) := by
    have key : ∀ t, Real.cos (2 * π * t) = c → |(parallelPoint δ t).2.1| = |w| := fun t ht => by
      rw [← sq_eq_sq_iff_abs_eq_abs, sq_parallelPoint hδ, hlev t ht, hP]
    rcases le_total w 0 with hw | hw
    · refine ⟨_, h01, by rw [hm, hcos], ?_⟩
      have h' := key (θ / (2 * π)) (by rw [hm, hcos])
      have hn : (parallelPoint δ (θ / (2 * π))).2.1 ≤ 0 := neg_nonpos.2 (div_nonneg
        (mul_nonneg (mul_nonneg hr.le (by rw [hm]; exact hsin)) (Real.sqrt_nonneg _)) two_pos.le)
      rw [abs_of_nonpos hn, abs_of_nonpos hw] at h'
      linarith
    · refine ⟨1 - θ / (2 * π), ⟨by linarith [h01.2], by linarith [h01.1]⟩,
        by rw [mul_sub, mul_one, hm, Real.cos_two_pi_sub, hcos], ?_⟩
      have h' := key (1 - θ / (2 * π))
        (by rw [mul_sub, mul_one, hm, Real.cos_two_pi_sub, hcos])
      have hn : 0 ≤ (parallelPoint δ (1 - θ / (2 * π))).2.1 := neg_nonneg.2
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hr.le (by
            rw [mul_sub, mul_one, hm, Real.sin_two_pi_sub]
            linarith)) (Real.sqrt_nonneg _)) two_pos.le)
      rw [abs_of_nonneg hn, abs_of_nonneg hw] at h'
      exact h'
  refine ⟨t, ht, Prod.ext rfl (Prod.ext hts ?_)⟩
  have := parallelPoint_level δ t
  rw [hlev t htc, hts] at this
  linarith

end

/-- The parallel at nought is the meridian. -/
theorem parallelPoint_zero (t : ℝ) : parallelPoint 0 t = meridianDisc (unitLoop t) := by
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  have ha : holeHalf 0 = 1 / 2 := by
    rw [holeHalf, show (1 / 4 : ℝ) - 0 ^ 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr : rimLevel 0 = 1 / 2 := by rw [rimLevel, ha]; norm_num
  have hy : parallelLevel 0 t = (1 + Real.cos (2 * π * t)) / 4 := by
    rw [parallelLevel, hr]; ring
  have hI := parallelLevel_mem 0 t
  rw [hr] at hI
  have key : Real.sin (2 * π * t) * √(parallelFactor 0 t) =
      Real.sin (2 * π * t) * √(meridianFactor (parallelLevel 0 t)) := by
    rcases eq_or_ne (Real.sin (2 * π * t)) 0 with hs | hs
    · rw [hs, zero_mul, zero_mul]
    have hpar := potential_parallelLevel h0 t
    rw [potential_eq_meridianFactor hI] at hpar
    have hs2 := Real.sin_sq_add_cos_sq (2 * π * t)
    have : Real.sin (2 * π * t) ^ 2 * (meridianFactor (parallelLevel 0 t) - parallelFactor 0 t)
        = 0 := by
      rw [hr, hy] at hpar
      rw [hy]
      linear_combination 16 * hpar +
        meridianFactor ((1 + Real.cos (2 * π * t)) / 4) * hs2
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs))]
  simp only [parallelPoint, meridianDisc, unitLoop_re, unitLoop_im, hr, ← hy]
  refine Prod.ext rfl (Prod.ext (by linear_combination (-1 / 4 : ℝ) * key) ?_)
  linear_combination (-(1 / 16) * (Real.sin (2 * π * t) * √(parallelFactor 0 t) +
    Real.sin (2 * π * t) * √(meridianFactor (parallelLevel 0 t)))) * key

variable {n : ℕ} (w : BraidWord (n + 1)) (k : Fin (codeWord w).length)

/-- The parallel at `δ` of the meridian of a handle. -/
def parallel {δ : ℝ} (hδ : |δ| < 1 / 2) :
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  (surfaceFunction w).curveOfSpace (fun t => handlePoint w k (parallelPoint δ t))
    ((contDiff_handlePoint w k).comp
      (contDiff_parallelPoint contDiff_const contDiff_id fun _ => hδ))
    (fun t => congrArg _ (periodic_parallelPoint δ t))
    (fun s t h => parallelPoint_eq_imp hδ ((handledSphere w).injOn_handle k
      (handleCore_subset (parallelPoint_mem_core hδ s))
      (handleCore_subset (parallelPoint_mem_core hδ t)) h))
    (fun t h => by
      have hd := ((contDiff_handlePoint w k).differentiable (by simp)
        (parallelPoint δ t)).hasFDerivAt.comp_hasDerivAt t
        ((contDiff_parallelPoint contDiff_const contDiff_id fun _ => hδ).differentiable (by simp)
          t).hasDerivAt
      refine deriv_parallelPoint_ne_zero hδ t ((injective_iff_map_eq_zero _).1
        (injective_fderiv_handlePoint_of_mem w k
          (handleCore_subset (parallelPoint_mem_core hδ t))) _ ?_)
      rw [← h]
      exact hd.deriv.symm)
    fun t => ((handledSphere w).zero_iff_bump k _
      (handleCore_subset (parallelPoint_mem_core hδ t))).2 (bump_parallelPoint hδ t)

theorem incl_parallel {δ : ℝ} (hδ : |δ| < 1 / 2) (t : ℝ) :
    incl (parallel w k hδ t) = handlePoint w k (parallelPoint δ t) :=
  rfl

/-- An isotopy inside the handle carries the meridian to its parallel. -/
theorem exists_isIsotopicToIdIn_parallel (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet)
    {δ : ℝ} (hδ : |δ| < 1 / 2) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (incl ⁻¹' (handlePoint w k '' handleCore)) h ∧
      ∀ t, h ((handledSphere w).meridian k t) = parallel w k hδ t := by
  set a : ℝ × ℝ → ℝ := fun p => δ * Real.smoothTransition p.1
  have ha : ∀ p, |a p| < 1 / 2 := fun p => by
    refine lt_of_le_of_lt ?_ hδ
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => handlePoint w k (parallelPoint (a p) p.2) :=
    (contDiff_handlePoint w k).comp (contDiff_parallelPoint
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)) contDiff_snd ha)
  let H : ℝ × ℝ → (surfaceFunction w).ZeroSet := fun p => parallel w k (ha p) p.2
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H := RegularFunction.contMDiff_of_incl hsm.contMDiff
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_of_family o hH
    (fun u _ => ⟨parallel w k (ha (u, 0)), fun t => rfl⟩)
    (fun u t => (parallel w k (ha (u, 0))).periodic t)
    (((handledSphere w).isOpen_image_core k).preimage
      RegularFunction.isEmbedding_incl.continuous)
    (fun u _ t => mem_image_of_mem _ (parallelPoint_mem_core (ha (u, t)) t))
  refine ⟨h, hh, fun t => ?_⟩
  have e0 : (handledSphere w).meridian k t = H (0, t) := by
    refine RegularFunction.isEmbedding_incl.injective ?_
    show handlePoint w k (meridianDisc (unitLoop t)) = handlePoint w k (parallelPoint (a (0, t)) t)
    rw [show a (0, t) = 0 by simp [a], parallelPoint_zero]
  rw [e0, hmove]
  refine RegularFunction.isEmbedding_incl.injective ?_
  show handlePoint w k (parallelPoint (a (1, t)) t) = handlePoint w k (parallelPoint δ t)
  rw [show a (1, t) = δ by simp [a]]

end HandleCalculus.Flat

end
