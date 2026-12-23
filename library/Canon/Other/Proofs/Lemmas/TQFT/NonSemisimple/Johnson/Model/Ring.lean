import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Spots

/-!
# The circles and the bands of the model graph

A circle is in front of the mirror above and behind the spine below, and at the depths between it
is over its hole or beyond the rim. Every band to the left of a curve that keeps moving in the
plane of the drawing is framed.

## Main results

* `Canon.JohnsonModel.ring_cases`
* `Canon.JohnsonModel.isFramedLinkBand_ring`
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (holeAbscissa)
open Skein.RibbonExamples (framedPoint contMDiff_framedPoint velocityWithin_eq)

lemma linearIndependent_leftField {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    LinearIndependent ℝ ![v, leftField v] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have e0 : a * v 0 + b * -v 1 = 0 := by simpa [leftField] using congrArg (fun q => q 0) h
  have e1 : a * v 1 + b * v 0 = 0 := by simpa [leftField] using congrArg (fun q => q 1) h
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    rcases hv with hv | hv <;> positivity
  exact ⟨(mul_eq_zero.1 (show a * (v 0 ^ 2 + v 1 ^ 2) = 0 by
      linear_combination v 0 * e0 + v 1 * e1)).resolve_right hn,
    (mul_eq_zero.1 (show b * (v 0 ^ 2 + v 1 ^ 2) = 0 by
      linear_combination v 0 * e1 - v 1 * e0)).resolve_right hn⟩

lemma contMDiff_leftBand {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) :
    ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ (leftBand c) := by
  refine contMDiff_framedPoint hc ?_
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [leftField]
  · exact (contDiff_euclidean.1 hd 1).neg
  · exact contDiff_euclidean.1 hd 0
  · exact contDiff_const

lemma velocityWithin_leftBand {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (leftBand c u).proj) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = deriv c t :=
  velocityWithin_eq c (hc.differentiable (by simp) t).hasDerivAt ht

variable (l : Layout)

lemma four_le_centre : (7 : ℝ) ≤ l.centre := by
  have : (1 : ℝ) ≤ l.genus := by exact_mod_cast Nat.one_le_iff_ne_zero.2 l.pair_lt.ne_bot
  unfold Layout.centre
  linarith

lemma spread_strictMono : StrictMono (spread l) := fun v v' h => by
  have hm := four_le_centre l
  have hS := smoothTransition.monotone (show v + 1 / 2 ≤ v' + 1 / 2 by linarith)
  have ha : 1 / (4 * (l.centre - 1 / 2)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have := div_lt_div_of_pos_right h (show (0 : ℝ) < 4 * (l.centre - 1 / 2) by linarith)
  unfold spread
  nlinarith

lemma spread_one : spread l 1 = 1 := by
  rw [spread, smoothTransition.one_of_one_le (by norm_num)]
  ring

lemma spread_neg_one : spread l (-1) = -1 := by
  rw [spread, smoothTransition.zero_of_nonpos (by norm_num)]
  ring

lemma ring_zero_mem (i : ℕ) (t : ℝ) : ring l i t 0 ∈ Icc (0 : ℝ) (2 * l.centre - 1) := by
  have hm := four_le_centre l
  have h1 := (spread_strictMono l).monotone (neg_one_le_cos (-(2 * π * t)))
  have h2 := (spread_strictMono l).monotone (cos_le_one (-(2 * π * t)))
  rw [spread_neg_one] at h1
  rw [spread_one] at h2
  simp only [ring, PiLp.toLp_apply, Matrix.cons_val_zero]
  constructor <;> nlinarith

lemma ring_one_mem (i : ℕ) (t : ℝ) :
    |ring l i t 1 - (holeAbscissa i + 3 / 4)| ≤ 71 / 1000 := by
  have h := sin_sq_add_cos_sq (-(2 * π * t))
  have h2 : (sin (-(2 * π * t)) + cos (-(2 * π * t))) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (sin (-(2 * π * t)) - cos (-(2 * π * t)))]
  have : |sin (-(2 * π * t)) + cos (-(2 * π * t))| ≤ 71 / 50 :=
    abs_le_of_sq_le_sq (by linarith) (by norm_num)
  show |holeAbscissa i + 3 / 4 + (sin (-(2 * π * t)) + cos (-(2 * π * t))) / 20 - _| ≤ _
  rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 20 by norm_num)]
  linarith

/-- At the depths between the back and the front a circle is close to the ends of its width. -/
theorem ring_cases (i : ℕ) (t : ℝ) (hz : |ring l i t 2| ≤ 2) :
    ring l i t 0 ≤ 1 / 8 ∨ 2 * l.centre - 9 / 8 ≤ ring l i t 0 := by
  have hm := four_le_centre l
  set θ := -(2 * π * t)
  have hz' : |1 + 4 * sin θ| ≤ 2 := hz
  obtain ⟨h1, h2⟩ := abs_le.1 hz'
  have hsq : 7 / 16 ≤ cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  have hpos : 0 < 4 * (l.centre - 1 / 2) := by linarith
  obtain ⟨m, hmdef⟩ : ∃ m, m = l.centre - 1 / 2 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by linarith
  rcases le_total (cos θ) 0 with hv | hv
  · left
    have hle : cos θ ≤ -(1 / 2) := by nlinarith
    show (l.centre - 1 / 2) * (1 + spread l (cos θ)) ≤ 1 / 8
    rw [spread, smoothTransition.zero_of_nonpos (by linarith), ← hmdef]
    calc m * (1 + ((1 - 1 / (4 * m)) * (2 * 0 - 1) + cos θ / (4 * m))) = (1 + cos θ) / 4 := by
          field_simp; ring
      _ ≤ 1 / 8 := by linarith
  · right
    have hle : 1 / 2 ≤ cos θ := by nlinarith
    show 2 * l.centre - 9 / 8 ≤ (l.centre - 1 / 2) * (1 + spread l (cos θ))
    rw [spread, smoothTransition.one_of_one_le (by linarith), ← hmdef]
    calc 2 * l.centre - 9 / 8 ≤ 2 * m - (1 - cos θ) / 4 := by linarith
      _ = m * (1 + ((1 - 1 / (4 * m)) * (2 * 1 - 1) + cos θ / (4 * m))) := by field_simp; ring

lemma contDiff_spread : ContDiff ℝ ∞ (spread l) := by
  have h : ContDiff ℝ ∞ fun v : ℝ => smoothTransition (v + 1 / 2) :=
    smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact (contDiff_const.mul ((contDiff_const.mul h).sub contDiff_const)).add
    (contDiff_id.div_const _)

lemma contDiff_ring (i : ℕ) : ContDiff ℝ ∞ (ring l i) := by
  have hθ : ContDiff ℝ ∞ fun t : ℝ => -(2 * π * t) := (contDiff_const.mul contDiff_id).neg
  have h0 : ContDiff ℝ ∞ fun t : ℝ =>
      (l.centre - 1 / 2) * (1 + spread l (cos (-(2 * π * t)))) :=
    contDiff_const.mul (contDiff_const.add ((contDiff_spread l).comp hθ.cos))
  have h1 : ContDiff ℝ ∞ fun t : ℝ => holeAbscissa i + 3 / 4 +
      (sin (-(2 * π * t)) + cos (-(2 * π * t))) / 20 :=
    contDiff_const.add ((hθ.sin.add hθ.cos).div_const _)
  exact RibbonGraphExamples.contDiff_vec h0 h1 (contDiff_const.add (contDiff_const.mul hθ.sin))

lemma deriv_ring_planar (i : ℕ) (t : ℝ) :
    deriv (ring l i) t 0 ≠ 0 ∨ deriv (ring l i) t 1 ≠ 0 := by
  have hm := four_le_centre l
  set θ := -(2 * π * t) with hθ
  have hd : HasDerivAt (fun t : ℝ => -(2 * π * t)) (-(2 * π)) t := by
    exact (((hasDerivAt_id t).const_mul (2 * π)).neg).congr_deriv (by simp)
  have hspread : HasDerivAt (spread l)
      ((1 - 1 / (4 * (l.centre - 1 / 2))) * (2 * deriv smoothTransition (cos θ + 1 / 2)) +
        1 / (4 * (l.centre - 1 / 2))) (cos θ) := by
    have h1 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (cos θ + 1 / 2)).hasDerivAt.comp (cos θ) ((hasDerivAt_id (cos θ)).add_const (1 / 2))
    rw [mul_one] at h1
    exact (((h1.const_mul 2).sub_const 1).const_mul _).add ((hasDerivAt_id _).div_const _)
  have hk : ∀ k : Fin 3, deriv (ring l i) t k = deriv (fun t => ring l i t k) t := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_ring l i).differentiable (by simp) t).hasDerivAt).deriv.symm
  have h0 := ((hspread.comp t hd.cos).const_add 1).const_mul (l.centre - 1 / 2)
  have h1 := (((hd.sin).add hd.cos).div_const 20).const_add (holeAbscissa i + 3 / 4)
  by_contra hc
  push Not at hc
  rw [hk, hk] at hc
  have e0 := (h0.congr_of_eventuallyEq (.of_forall fun u => by simp [ring])).deriv.symm.trans hc.1
  have e1 := (h1.congr_of_eventuallyEq (.of_forall fun u => by simp [ring])).deriv.symm.trans hc.2
  have hslope : 0 < (1 - 1 / (4 * (l.centre - 1 / 2))) *
      (2 * deriv smoothTransition (cos θ + 1 / 2)) + 1 / (4 * (l.centre - 1 / 2)) := by
    have h1 : 1 / (4 * (l.centre - 1 / 2)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : (0 : ℝ) < 1 / (4 * (l.centre - 1 / 2)) := div_pos one_pos (by linarith)
    nlinarith [smoothTransition.monotone.deriv_nonneg (x := cos θ + 1 / 2)]
  have hs : sin θ = 0 := by
    rcases mul_eq_zero.1 e0 with h | h
    · linarith
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hslope.ne'
    · simpa [θ, pi_ne_zero] using h
  have hcos : cos θ = 0 := by
    simpa [← hθ, hs, pi_ne_zero] using e1
  have := sin_sq_add_cos_sq θ
  rw [hs, hcos] at this
  norm_num at this

lemma ring_inj {i j : ℕ} {s t : ℝ} (h : ring l i s = ring l j t) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hm := four_le_centre l
  have hi := ring_one_mem l i s
  have hj := ring_one_mem l j t
  rw [h] at hi
  obtain ⟨a1, a2⟩ := abs_le.1 hi
  obtain ⟨b1, b2⟩ := abs_le.1 hj
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · linarith [Layout.holeAbscissa_add_three_le h']
    · exact h'
    · linarith [Layout.holeAbscissa_add_three_le h']
  have e0 := congrArg (fun q => q 0) h
  have e2 := congrArg (fun q => q 2) h
  simp [ring] at e0 e2
  have hcos : cos (2 * π * s) = cos (2 * π * t) := (spread_strictMono l).injective
    (by simpa [(by linarith : l.centre - 2⁻¹ ≠ 0)] using e0)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos e2)
  refine ⟨rfl, -k, ?_⟩
  push_cast
  nlinarith [pi_pos]

lemma isFramedLinkBand_ring :
    IsFramedLinkBand fun i : Fin l.genus => leftBand (ring l i) where
  smooth i := contMDiff_leftBand (contDiff_ring l i)
  periodic i t := by
    have hp : Function.Periodic (ring l i) 1 := fun u => by
      have e : -(2 * π * (u + 1)) = -(2 * π * u) - 2 * π := by ring
      simp only [ring, e, cos_sub_two_pi, sin_sub_two_pi]
    have hd : deriv (ring l i) (t + 1) = deriv (ring l i) t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext hp)
    show framedPoint _ _ = framedPoint _ _
    rw [hp, hd]
  injective i j s t h := by
    obtain ⟨hij, hk⟩ := ring_inj l h
    exact ⟨Fin.ext hij, hk⟩
  independent i t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) (ring l i) t, leftField (deriv (ring l i) t)]
    rw [RibbonGraphExamples.curveVelocity_eq_deriv]
    exact linearIndependent_leftField (deriv_ring_planar l i t)

end Canon.JohnsonModel

end
