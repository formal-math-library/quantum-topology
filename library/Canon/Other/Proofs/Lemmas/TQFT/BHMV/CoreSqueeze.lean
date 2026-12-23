import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.RadialPush
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# Squeezing the region of genus one to its core circle

The core of the region of genus one is the circle of squared radius `9 / 4` about `(3, 0)`. A
radial diffeomorphism of the plane about this point, linear near it, fixes the circle and carries
the region into an arbitrarily thin band around the circle.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein.Torus (planeManifoldOrientation)
open Skein.Plumbing (radiusSq contDiff_radiusSq radiusSq_smul radiusSq_nonneg)

/-- The centre of the hole of the region of genus one. -/
def holeCentre : ℝ × ℝ := (3, 0)

/-- The squared radius after the squeeze to the core, as a function of that before. -/
def squeezeProfile (e r : ℝ) : ℝ := e * r + (1 - e) * (9 / 4) * smoothTransition (4 * r - 1)

/-- The squared factor of the squeeze to the core. -/
def squeezeFactor (e r : ℝ) : ℝ :=
  e + (1 - e) * (9 / 4) * (smoothTransition (4 * r - 1) / r)

lemma squeezeProfile_eq (e r : ℝ) : squeezeProfile e r = squeezeFactor e r * r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [squeezeProfile, squeezeFactor, smoothTransition.zero_of_nonpos]
  · rw [squeezeProfile, squeezeFactor]
    field_simp

lemma smoothTransition_div_nonneg (r : ℝ) : 0 ≤ smoothTransition (4 * r - 1) / r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith)]
  · exact div_nonneg (smoothTransition.nonneg _) hr.le

lemma squeezeFactor_pos {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (r : ℝ) : 0 < squeezeFactor e r := by
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 he') (by norm_num : (0 : ℝ) ≤ 9 / 4))
    (smoothTransition_div_nonneg r)
  rw [squeezeFactor]
  linarith

lemma squeezeFactor_of_le {e r : ℝ} (hr : r ≤ 1 / 4) : squeezeFactor e r = e := by
  simp [squeezeFactor, smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith)]

lemma squeezeProfile_of_ge {e r : ℝ} (hr : 1 / 2 ≤ r) :
    squeezeProfile e r = 9 / 4 + e * (r - 9 / 4) := by
  rw [squeezeProfile, smoothTransition.one_of_one_le (by linarith)]
  ring

lemma contDiff_squeezeFactor (e : ℝ) : ContDiff ℝ ∞ (squeezeFactor e) := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases eq_or_ne r 0 with rfl | hr
  · refine (contDiffAt_const (c := e)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    exact squeezeFactor_of_le hx
  · exact contDiffAt_const.add (contDiffAt_const.mul (((smoothTransition.contDiff.contDiffAt).comp
      r ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).div contDiffAt_id hr))

lemma deriv_squeezeProfile_pos {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (r : ℝ) :
    0 < deriv (squeezeProfile e) r := by
  have hT : Differentiable ℝ fun x => smoothTransition (4 * x - 1) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).comp (by fun_prop)
  have h0 : 0 ≤ deriv (fun x => smoothTransition (4 * x - 1)) r :=
    (smoothTransition.monotone.comp fun a b h => by linarith).deriv_nonneg
  have : deriv (squeezeProfile e) r =
      e + (1 - e) * (9 / 4) * deriv (fun x => smoothTransition (4 * x - 1)) r :=
    (((hasDerivAt_id r).const_mul e).add
      ((hT r).hasDerivAt.const_mul ((1 - e) * (9 / 4)))).deriv.trans (by ring)
  rw [this]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 he') (by norm_num : (0 : ℝ) ≤ 9 / 4)) h0
  linarith

lemma contDiff_squeezeProfile (e : ℝ) : ContDiff ℝ ∞ (squeezeProfile e) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The squeeze to the core. -/
def coreSqueeze (e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  holeCentre + √(squeezeFactor e (radiusSq (q - holeCentre))) • (q - holeCentre)

/-- A diffeomorphism of the plane fixes the core and carries the region of genus one into a given
band around it. -/
theorem exists_coreSqueeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ s l : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ l ∧ Function.LeftInverse l s ∧
      Function.RightInverse l s ∧
      IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation s ∧
      (∀ q, radiusSq (q - holeCentre) = 9 / 4 → s q = q) ∧
      MapsTo s (planarRegion 1) {q | |radiusSq (q - holeCentre) - 9 / 4| < δ} := by
  set e := min (1 / 2) (δ / 64)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hF := squeezeFactor_pos he he1
  have hp : Differentiable ℝ (squeezeProfile e) :=
    (contDiff_squeezeProfile e).differentiable (by simp)
  set P := Manifold.linePartialHomeomorph (squeezeProfile e) hp
    (deriv_squeezeProfile_pos he he1)
  have hrange : range (squeezeProfile e) = univ := by
    refine (Continuous.surjective hp.continuous ?_ ?_).range_eq
    · refine Filter.tendsto_atTop_mono' _ ?_ ((Filter.tendsto_id.const_mul_atTop he))
      filter_upwards with r
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 he1) (by norm_num : (0 : ℝ) ≤ 9 / 4))
        (smoothTransition.nonneg (4 * r - 1))
      simp only [squeezeProfile, id]
      linarith
    · refine Filter.Tendsto.congr' ?_ ((Filter.tendsto_id.const_mul_atBot he))
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with r hr
      simp [squeezeProfile, smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith)]
  have hsymm : ContDiff ℝ ∞ P.symm := by
    rw [← contDiffOn_univ, ← hrange]
    exact Manifold.contDiffOn_linePartialHomeomorph_symm (contDiff_squeezeProfile e)
  have hinv : ∀ r, P.symm (squeezeProfile e r) = r :=
    Manifold.linePartialHomeomorph_symm_apply_self
  have hinv' : ∀ r, squeezeProfile e (P.symm r) = r := fun r => by
    obtain ⟨x, rfl⟩ := (hrange.symm ▸ mem_univ r : r ∈ range (squeezeProfile e))
    rw [hinv]
  have hrad : ∀ q, radiusSq (coreSqueeze e q - holeCentre) =
      squeezeProfile e (radiusSq (q - holeCentre)) := fun q => by
    rw [coreSqueeze, add_sub_cancel_left, radiusSq_smul, sq_sqrt (hF _).le, squeezeProfile_eq]
  let l : ℝ × ℝ → ℝ × ℝ := fun w =>
    holeCentre + (√(squeezeFactor e (P.symm (radiusSq (w - holeCentre)))))⁻¹ • (w - holeCentre)
  have hls : Function.LeftInverse l (coreSqueeze e) := fun q => by
    show holeCentre + _ = q
    rw [hrad, hinv, coreSqueeze, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (sqrt_ne_zero'.2 (hF _)), one_smul, add_sub_cancel]
  have hsl : Function.RightInverse l (coreSqueeze e) := fun w => by
    set ρ := P.symm (radiusSq (w - holeCentre))
    have hρ : radiusSq (l w - holeCentre) = ρ := by
      show radiusSq (holeCentre + _ - holeCentre) = ρ
      rw [add_sub_cancel_left, radiusSq_smul, inv_pow, sq_sqrt (hF _).le]
      have h := hinv' (radiusSq (w - holeCentre))
      rw [squeezeProfile_eq] at h
      exact (inv_mul_eq_iff_eq_mul₀ (hF ρ).ne').2 h.symm
    rw [coreSqueeze, hρ]
    show holeCentre + _ • (holeCentre + _ - holeCentre) = w
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (sqrt_ne_zero'.2 (hF _)), one_smul,
      add_sub_cancel]
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => q - holeCentre := contDiff_id.sub contDiff_const
  have hsc : ContDiff ℝ ∞ (coreSqueeze e) :=
    contDiff_const.add ((((contDiff_squeezeFactor e).comp (contDiff_radiusSq.comp hc)).sqrt
      fun q => (hF _).ne').smul hc)
  have hlc : ContDiff ℝ ∞ l :=
    contDiff_const.add (((((contDiff_squeezeFactor e).comp
      (hsymm.comp (contDiff_radiusSq.comp hc))).sqrt fun q => (hF _).ne').inv
        fun q => sqrt_ne_zero'.2 (hF _)).smul hc)
  have ho : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      (coreSqueeze e) := by
    have hb : ∀ q, Function.Bijective
        (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (coreSqueeze e) q) := fun q =>
      bijective_differential_of_leftInverse (hsc.contMDiff.mdifferentiableAt (by simp))
        (hlc.contMDiff.mdifferentiableAt (by simp)) hls
    have heq : coreSqueeze e =ᶠ[𝓝 holeCentre]
        fun q => holeCentre + √e • (q - holeCentre) := by
      have : ∀ᶠ q in 𝓝 holeCentre, radiusSq (q - holeCentre) ≤ 1 / 4 :=
        (contDiff_radiusSq.comp hc).continuous.continuousAt.eventually
          (eventually_le_nhds (by simp [radiusSq]))
      filter_upwards [this] with q hq
      rw [coreSqueeze, squeezeFactor_of_le hq]
    have h1 : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
        (coreSqueeze e) holeCentre := by
      have hd : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (coreSqueeze e) holeCentre =
          √e • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _ = _
        rw [mfderiv_eq_fderiv, heq.fderiv_eq]
        exact ((((hasFDerivAt_id holeCentre).sub_const holeCentre).const_smul √e).const_add
          holeCentre).fderiv
      show PreservesOrientation
        (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (coreSqueeze e) holeCentre).toLinearMap
        Skein.Torus.planeOrientation Skein.Torus.planeOrientation
      rw [hd]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (by simp [he, sqrt_pos])
    exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hsc.contMDiff.of_le (by simp)).contMDiffAt) (fun y _ => hb y)
      (mem_univ _) h1 (mem_univ q)
  refine ⟨coreSqueeze e, l, hsc, hlc, hls, hsl, ho, fun q hq => ?_, fun q hq => ?_⟩
  · have h9 : squeezeFactor e (9 / 4) = 1 := by
      have h := squeezeProfile_eq e (9 / 4)
      rw [squeezeProfile_of_ge (by norm_num)] at h
      linarith
    rw [coreSqueeze, hq, h9, sqrt_one, one_smul, add_sub_cancel]
  · obtain ⟨h1, h2⟩ := mem_planarRegion.1 hq
    have h2 := h2 0
    norm_num at h1 h2
    set r := radiusSq (q - holeCentre) with hr
    have hr' : r = (q.1 - 3) ^ 2 + q.2 ^ 2 := by simp [hr, radiusSq, holeCentre]
    have hlo : 1 < r := by linarith
    have hhi : r < 64 := by rw [hr']; nlinarith [sq_nonneg (q.1 + 5), sq_nonneg (q.2)]
    show |radiusSq (coreSqueeze e q - holeCentre) - 9 / 4| < δ
    rw [hrad, ← hr, squeezeProfile_of_ge (by linarith), add_sub_cancel_left, abs_mul,
      abs_of_pos he]
    calc e * |r - 9 / 4| ≤ δ / 64 * |r - 9 / 4| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < δ / 64 * 64 :=
          mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, by linarith⟩) (by positivity)
      _ = δ := by ring

end Canon.BHMVPlanar
