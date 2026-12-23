import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Threading
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The twice-punctured disc and its standard curves

The open disc of radius four with the two points `(±2, 0)` removed, oriented by the plane, the
three loops parallel to its boundary circles, and the figure-eight knot diagrams around both
punctures in its thickening.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Module

namespace Canon.Skein

/-- The twice-punctured disc: the points `(x, y)` of the plane with `x² + y² < 16`, other
than `(2, 0)` and `(-2, 0)`.


-/
def twicePuncturedDisc : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p | p.1 ^ 2 + p.2 ^ 2 < 16} ∩ ({(2, 0), (-2, 0)} : Set (ℝ × ℝ))ᶜ,
    (isOpen_lt (by fun_prop) continuous_const).inter (Set.toFinite _).isClosed.isOpen_compl⟩

lemma mem_twicePuncturedDisc_of {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 < 16) (h₁ : p ≠ (2, 0))
    (h₂ : p ≠ (-2, 0)) : p ∈ twicePuncturedDisc :=
  ⟨h, fun e => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e; tauto⟩

namespace TwicePuncturedDisc

/-- The orientation of the twice-punctured disc restricted from the plane, with first axis then
second axis positive.


-/
def orientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  Torus.planeManifoldOrientation.comap Subtype.val contMDiff_subtype_val
    (ManifoldOrientation.bijective_differential_val twicePuncturedDisc)

/-- The point of the disc at angle `2πt` on the circle of radius `r` around `(c, 0)`. -/
def circlePoint (c r t : ℝ) : ℝ × ℝ := (c + r * cos (2 * π * t), r * sin (2 * π * t))

lemma contDiff_circlePoint (c r : ℝ) : ContDiff ℝ ∞ (circlePoint c r) := by
  unfold circlePoint; fun_prop

lemma hasDerivAt_circlePoint (c r t : ℝ) : HasDerivAt (circlePoint c r)
    (r * (-sin (2 * π * t) * (2 * π)), r * (cos (2 * π * t) * (2 * π))) t := by
  have h := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at h
  exact ((h.cos.const_mul r).const_add c).prodMk (h.sin.const_mul r)

/-- A smooth curve in the plane with values in the disc, as a curve in the disc. -/
lemma contMDiff_codRestrict {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : ∀ t, f t ∈ twicePuncturedDisc) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t => (⟨f t, hm t⟩ : twicePuncturedDisc) :=
  fun t => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ Set.univ t).1 (hf.contMDiff t)

/-- A simple closed curve in the disc given by a periodic immersion of the plane. -/
def curveOfPlane (f : ℝ → ℝ × ℝ) (hf : ContDiff ℝ ∞ f) (hm : ∀ t, f t ∈ twicePuncturedDisc)
    (hper : Function.Periodic f 1) (hinj : ∀ s t, f s = f t → ∃ n : ℤ, t = s + n)
    (himm : ∀ t, deriv f t ≠ 0) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc where
  toFun t := ⟨f t, hm t⟩
  contMDiff_toFun := contMDiff_codRestrict hf hm
  periodic t := Subtype.ext (hper t)
  injective_mod s t h := hinj s t (congrArg Subtype.val h)
  immersion t h0 := by
    apply himm t
    have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_codRestrict hf hm).mdifferentiableAt (by simp) (x := t))
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f t (1 : ℝ) = 0 := by
      rw [show f = Subtype.val ∘ (fun t => (⟨f t, hm t⟩ : twicePuncturedDisc)) from rfl, hd]
      exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Subtype.val
        (⟨f t, hm t⟩ : twicePuncturedDisc) w) h0).trans (ContinuousLinearMap.map_zero _)
    rw [mfderiv_eq_fderiv] at h1
    exact h1

lemma circlePoint_injective {c r : ℝ} (hr : r ≠ 0) (s t : ℝ)
    (h : circlePoint c r s = circlePoint c r t) : ∃ n : ℤ, t = s + n := by
  simp only [circlePoint, Prod.mk.injEq, add_right_inj] at h
  have hc := mul_left_cancel₀ hr h.1
  have hs := mul_left_cancel₀ hr h.2
  have : (2 * π * t : Real.Angle) = (2 * π * s : ℝ) :=
    Real.Angle.cos_sin_inj hc.symm hs.symm
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
  exact ⟨n, by nlinarith [Real.pi_pos, hn]⟩

/-- A round circle of radius `r` around `(c, 0)` missing both punctures, as a simple closed
curve. -/
def circleCurve (c r : ℝ) (hr : 0 < r) (hb : |c| + r < 4) (h₁ : |2 - c| ≠ r)
    (h₂ : |-2 - c| ≠ r) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  curveOfPlane (circlePoint c r) (contDiff_circlePoint c r)
    (fun t => by
      have hcs := Real.sin_sq_add_cos_sq (2 * π * t)
      have hsq : r ^ 2 * sin (2 * π * t) ^ 2 + r ^ 2 * cos (2 * π * t) ^ 2 = r ^ 2 := by
        rw [← mul_add, hcs, mul_one]
      refine mem_twicePuncturedDisc_of ?_ (fun h => ?_) (fun h => ?_)
      · simp only [circlePoint]
        have : c * (r * cos (2 * π * t)) ≤ |c| * r := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hr.le (abs_cos_le_one _)) (abs_nonneg _)
        nlinarith [sq_abs c, abs_nonneg c]
      · simp only [circlePoint, Prod.mk.injEq] at h
        apply h₁
        rw [← abs_of_pos hr, ← sq_eq_sq_iff_abs_eq_abs]
        have h1 : r * cos (2 * π * t) = 2 - c := by linarith [h.1]
        rw [← h1, mul_pow]
        have h2 : r ^ 2 * sin (2 * π * t) ^ 2 = 0 := by rw [← mul_pow, h.2]; ring
        linarith
      · simp only [circlePoint, Prod.mk.injEq] at h
        apply h₂
        rw [← abs_of_pos hr, ← sq_eq_sq_iff_abs_eq_abs]
        have h1 : r * cos (2 * π * t) = -2 - c := by linarith [h.1]
        rw [← h1, mul_pow]
        have h2 : r ^ 2 * sin (2 * π * t) ^ 2 = 0 := by rw [← mul_pow, h.2]; ring
        linarith)
    (fun t => by
      simp only [circlePoint, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (circlePoint_injective hr.ne')
    (fun t h => by
      rw [(hasDerivAt_circlePoint c r t).deriv, Prod.mk_eq_zero] at h
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      simp [hr.ne', Real.pi_ne_zero] at h
      rw [h.1, h.2] at this
      norm_num at this)

/-- The loop around the puncture `(-2, 0)` alone, of radius `1`.

-/
def loopLeft : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  circleCurve (-2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The loop around the puncture `(2, 0)` alone, of radius `1`.

-/
def loopRight : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  circleCurve 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The loop around both punctures, parallel to the outer circle, of radius `7/2`.

-/
def loopOuter : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  circleCurve 0 (7 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The point of the figure eight at angle `θ = 2πt`: `(3 sin θ, sin 2θ)`. -/
def eightPoint (t : ℝ) : ℝ × ℝ := (3 * sin (2 * π * t), sin (2 * (2 * π * t)))

lemma eightPoint_mem (t : ℝ) : eightPoint t ∈ twicePuncturedDisc := by
  have hcs := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [eightPoint, sin_two_mul]
  have hlt : (3 * sin (2 * π * t)) ^ 2 +
      (2 * sin (2 * π * t) * cos (2 * π * t)) ^ 2 < 16 := by
    nlinarith [sq_nonneg (sin (2 * π * t)), sq_nonneg (cos (2 * π * t))]
  refine mem_twicePuncturedDisc_of hlt (fun h => ?_) (fun h => ?_) <;>
  · simp only [Prod.mk.injEq] at h
    have h1 : sin (2 * π * t) * cos (2 * π * t) = 0 := by linarith [h.2]
    rcases mul_eq_zero.1 h1 with h' | h' <;> rw [h'] at hcs <;> nlinarith [h.1]

lemma hasDerivAt_eightPoint (t : ℝ) : HasDerivAt eightPoint
    (3 * (cos (2 * π * t) * (2 * π)), cos (2 * (2 * π * t)) * (2 * (2 * π))) t := by
  have h := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at h
  exact (h.sin.const_mul 3).prodMk (h.const_mul 2).sin

/-- The height at angle `θ = 2πt` and displacement `u` of the band of a figure eight: the value
`1/2 + c cos θ + sin (8u) / 8`. -/
def eightHeight (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 + c * cos (2 * π * p.1) + sin (8 * p.2) / 8

lemma eightHeight_mem {c : ℝ} (hc : |c| ≤ 1 / 4) (p : ℝ × ℝ) :
    eightHeight c p ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : |c * cos (2 * π * p.1)| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hc
  rw [abs_le] at h
  unfold eightHeight
  constructor <;> linarith [neg_one_le_sin (8 * p.2), sin_le_one (8 * p.2)]

/-- A band over the figure eight at height `1/2 + c cos θ`, whose displacement is vertical with
unit speed at the central line. -/
def eightBand (c : ℝ) (hc : |c| ≤ 1 / 4) (p : ℝ × ℝ) : twicePuncturedDisc × openUnitInterval :=
  (⟨eightPoint p.1, eightPoint_mem p.1⟩, ⟨eightHeight c p, eightHeight_mem hc p⟩)

lemma contMDiff_eightBand (c : ℝ) (hc : |c| ≤ 1 / 4) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (eightBand c hc) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => eightPoint p.1 := by unfold eightPoint; fun_prop
  have h2 : ContDiff ℝ ∞ (eightHeight c) := by unfold eightHeight; fun_prop
  exact ContMDiff.prodMk
    (fun p => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ Set.univ p).1 (h1.contMDiff p))
    (Skein.contMDiff_iff_val.2 h2.contMDiff)

lemma fderiv_eightPoint_injective (c : ℝ) (t u : ℝ) (hu : |u| ≤ 1 / 8) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => ((eightPoint p.1, eightHeight c p) : (ℝ × ℝ) × ℝ)) (t, u)) := by
  have ht := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at ht
  have hh : HasFDerivAt (fun p : ℝ × ℝ => 1 / 2 + c * cos (2 * π * p.1)) _ (t, u) :=
    (((ht.cos.const_mul c).const_add (1 / 2)).hasFDerivAt).comp (f := fun p : ℝ × ℝ => p.1) (t, u)
      hasFDerivAt_fst
  have hu' := (hasDerivAt_id u).const_mul 8
  rw [mul_one] at hu'
  have hk : HasFDerivAt (fun p : ℝ × ℝ => sin (8 * p.2) / 8) _ (t, u) :=
    ((hu'.sin.div_const 8).hasFDerivAt).comp (f := fun p : ℝ × ℝ => p.2) (t, u) hasFDerivAt_snd
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ((eightPoint p.1, eightHeight c p) : (ℝ × ℝ) × ℝ)) _
      (t, u) :=
    ((hasDerivAt_eightPoint t).hasFDerivAt.comp (f := fun p : ℝ × ℝ => p.1) (t, u)
      hasFDerivAt_fst).prodMk (hh.add hk)
  rw [hd.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  rw [abs_le] at hu
  have hcos : 0 < cos (8 * u) :=
    Real.cos_pos_of_le_one (abs_le.2 ⟨by linarith, by linarith⟩)
  have hcs := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.add_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_eq_zero,
    id_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ha : a = 0 := by
    by_contra ha
    have hπ := Real.pi_ne_zero
    simp [ha, hπ] at h1 h2
    rw [cos_two_mul, h1] at h2
    norm_num at h2
  subst ha
  simp [hcos.ne'] at h3
  simp [h3]

lemma isSmoothBand_eightBand (c : ℝ) (hc : |c| ≤ 1 / 4) (hc' : 1 / 8 < |c|) :
    IsSmoothBand (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (eightBand c hc) (1 / 8) where
  width_pos := by norm_num
  smooth := contMDiff_eightBand c hc
  periodic u t := Prod.ext
    (Subtype.ext (by
      show eightPoint (t + 1) = eightPoint t
      simp only [eightPoint, mul_add, mul_one, sin_add_two_pi, Prod.mk.injEq, true_and]
      rw [show 2 * (2 * π * t) + 2 * (2 * π) = 2 * (2 * π * t) + 2 * π + 2 * π from by ring,
        sin_add_two_pi, sin_add_two_pi]))
    (Subtype.ext (by
      show eightHeight c (t + 1, u) = eightHeight c (t, u)
      simp only [eightHeight, mul_add, mul_one, cos_add_two_pi]))
  injective t t' u u' hu hu' h := by
    have hp : eightPoint t = eightPoint t' :=
      congrArg (fun p : twicePuncturedDisc × openUnitInterval => (p.1 : ℝ × ℝ)) h
    have hh : eightHeight c (t, u) = eightHeight c (t', u') :=
      congrArg (fun p => ((Prod.snd p : openUnitInterval) : ℝ)) h
    simp only [eightPoint, Prod.mk.injEq] at hp
    simp only [eightHeight] at hh
    have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith [hp.1]
    have hco : cos (2 * π * t) = cos (2 * π * t') := by
      have h2 := hp.2
      simp only [sin_two_mul, ← hs] at h2
      rcases eq_or_ne (sin (2 * π * t)) 0 with h0 | h0
      · have ht := Real.sin_sq_add_cos_sq (2 * π * t)
        have ht' := Real.sin_sq_add_cos_sq (2 * π * t')
        rw [h0] at ht
        rw [← hs, h0] at ht'
        have hsq : cos (2 * π * t) ^ 2 = cos (2 * π * t') ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
        · exact e
        · exfalso
          have hd : c * (2 * cos (2 * π * t)) = (sin (8 * u') - sin (8 * u)) / 8 := by
            rw [e] at hh ⊢; linarith
          have h1 : |c * (2 * cos (2 * π * t))| = 2 * |c| := by
            have : |cos (2 * π * t)| = 1 :=
              (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs]; linarith)
            rw [abs_mul, abs_mul, this]; norm_num; ring
          have h3 : |c * (2 * cos (2 * π * t))| ≤ 1 / 4 := by
            rw [hd, abs_le]
            constructor <;> linarith [sin_le_one (8 * u), neg_one_le_sin (8 * u),
              sin_le_one (8 * u'), neg_one_le_sin (8 * u')]
          linarith
      · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) (by linarith)
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hco.symm hs.symm)
    rw [hco] at hh
    rw [abs_le] at hu hu'
    have h8 : 8 * u = 8 * u' := Real.injOn_sin
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ (by linarith)
    exact ⟨by linarith, n, by nlinarith [Real.pi_pos, hn]⟩
  immersion t u hu := by
    intro v w hvw
    apply fderiv_eightPoint_injective c t u hu
    have hc1 := contMDiff_eightBand c hc
    let ψ : twicePuncturedDisc × openUnitInterval → (ℝ × ℝ) × ℝ := fun q => (q.1.1, q.2.1)
    have hψ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ ψ :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
        (contMDiff_subtype_val.comp contMDiff_snd)
    have hcomp := mfderiv_comp (t, u) (hψ.mdifferentiableAt (by simp))
      (hc1.mdifferentiableAt (by simp) (x := (t, u)))
    rw [mfderiv_eq_fderiv] at hcomp
    have key := fun z => DFunLike.congr_fun hcomp z
    exact (key v).trans ((congrArg (fun z => mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ψ (eightBand c hc (t, u)) z) hvw).trans (key w).symm)

/-- The figure eight lifted to height `1/2 + c cos θ`, with vertical framing, as a framed knot. -/
def eightKnot (c : ℝ) (hc : |c| ≤ 1 / 4) (hc' : 1 / 8 < |c|) :
    FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval) :=
  (isSmoothBand_eightBand c hc hc').longitudes (n := 1) (fun _ => 0)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by norm_num)

/-- The vertically framed figure-eight knot `γ` with one self-crossing, one lobe around each
puncture: over `θ ↦ (3 sin θ, sin 2θ)` at height `1/2 + 1/4 cos θ`, so that at the crossing
the branch of positive slope is the upper one and the A-smoothing separates the two lobes.


-/
def figureEight :
    FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval) :=
  eightKnot (1 / 4) (by norm_num) (by norm_num)

/-- The figure-eight knot `γ̄` with the same projection as `γ` and the opposite crossing.


-/
def figureEightBar :
    FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval) :=
  eightKnot (-1 / 4) (by norm_num) (by norm_num)

end TwicePuncturedDisc

end Canon.Skein

end
