import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Keeps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profiles of upright fingers

An upright finger in a window has a level with its only critical time at the centre and a place
whose first coordinate has the sign of the time. Such curves do not meet themselves and are framed
transversally, and so are their mixtures.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein

/-- A smooth even bump: one up to `r / 2` from zero, zero from `r` on. -/
def centreBump (r u : ℝ) : ℝ := 1 - Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3)

/-- The bump is smooth. -/
lemma contDiff_centreBump (r : ℝ) : ContDiff ℝ ∞ (centreBump r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.div_const r).pow 2)).sub contDiff_const))

/-- The bump lies between zero and one. -/
lemma centreBump_mem (r u : ℝ) : centreBump r u ∈ Icc (0 : ℝ) 1 := by
  constructor <;> unfold centreBump <;>
    linarith [Real.smoothTransition.le_one (4 / 3 * (u / r) ^ 2 - 1 / 3),
      Real.smoothTransition.nonneg (4 / 3 * (u / r) ^ 2 - 1 / 3)]

/-- The bump is one near zero. -/
lemma centreBump_one {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r / 2) : centreBump r u = 1 := by
  rw [centreBump, Real.smoothTransition.zero_of_nonpos, sub_zero]
  have h : (u / r) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [sq_le_sq, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_of_pos (one_half_pos (α := ℝ))]
    linarith
  linarith

/-- The bump vanishes away from zero. -/
lemma centreBump_zero {r u : ℝ} (hr : 0 < r) (hu : r ≤ |u|) : centreBump r u = 0 := by
  rw [centreBump, Real.smoothTransition.one_of_one_le, sub_self]
  have h : (1 : ℝ) ^ 2 ≤ (u / r) ^ 2 := by
    rw [sq_le_sq, abs_one, abs_div, abs_of_pos hr, le_div_iff₀ hr]
    linarith
  linarith

/-- The bump falls away from zero. -/
lemma mul_deriv_centreBump_nonpos (r u : ℝ) : u * deriv (centreBump r) u ≤ 0 := by
  have ht := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 / 3 * (u / r) ^ 2 - 1 / 3)
  have h : HasDerivAt (centreBump r) (-(deriv Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3) *
      (4 / 3 * (2 * (u / r) * (1 / r))))) u := by
    have hin : HasDerivAt (fun u : ℝ => 4 / 3 * (u / r) ^ 2 - 1 / 3)
        (4 / 3 * (2 * (u / r) * (1 / r))) u :=
      ((((hasDerivAt_id u).div_const r).fun_pow 2).const_mul (4 / 3 : ℝ)).sub_const _
        |>.congr_deriv (by simp)
    exact (HasDerivAt.comp (h := fun u : ℝ => 4 / 3 * (u / r) ^ 2 - 1 / 3) u ht.hasDerivAt
      hin).const_sub 1
  rw [h.deriv]
  have h₀ : 0 ≤ deriv Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have : 0 ≤ deriv Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3) *
      (4 / 3 * (2 * (u * (1 / r)) ^ 2)) := mul_nonneg h₀ (by positivity)
  calc u * -(deriv Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3) *
        (4 / 3 * (2 * (u / r) * (1 / r))))
      = -(deriv Real.smoothTransition (4 / 3 * (u / r) ^ 2 - 1 / 3) *
        (4 / 3 * (2 * (u * (1 / r)) ^ 2))) := by ring
    _ ≤ 0 := neg_nonpos.2 this

/-- A function vanishing at zero whose derivative is non-negative has the sign of its variable. -/
lemma mul_self_nonneg_of_deriv_nonneg {f : ℝ → ℝ} {η : ℝ} (h0 : f 0 = 0)
    (hf : ∀ x ∈ Ioo (-η) η, DifferentiableAt ℝ f x) (hd : ∀ x ∈ Ioo (-η) η, 0 ≤ deriv f x) {u : ℝ}
    (hu : u ∈ Ioo (-η) η) : 0 ≤ u * f u := by
  have hm : MonotoneOn f (Ioo (-η) η) := monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableWithinAt)
    fun x hx => hd x (interior_subset hx)
  have hz : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  rcases le_total 0 u with h | h
  · exact mul_nonneg h (h0 ▸ hm hz hu h)
  · exact mul_nonneg_of_nonpos_of_nonpos h (h0 ▸ hm hu hz h)

/-- A function vanishing at zero whose derivative has the sign of its variable is non-negative. -/
lemma nonneg_of_mul_deriv_nonneg {f : ℝ → ℝ} {η : ℝ} (h0 : f 0 = 0)
    (hf : ∀ x ∈ Ioo (-η) η, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ Ioo (-η) η, 0 ≤ x * deriv f x) {u : ℝ} (hu : u ∈ Ioo (-η) η) : 0 ≤ f u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hsub : Icc u 0 ⊆ Ioo (-η) η := fun x hx =>
      ⟨by linarith [hu.1, hx.1], by linarith [hu.1, hu.2, hx.2]⟩
    obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f h
      (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
      fun y hy => (hf y (hsub (Ioo_subset_Icc_self hy))).differentiableWithinAt
    have := hd x (hsub (Ioo_subset_Icc_self hx))
    rw [e, h0] at this
    have h1 : x * ((0 - f u) / (0 - u)) = f u * (x / u) := by
      rw [zero_sub, zero_sub, neg_div_neg_eq]
      ring
    rw [h1] at this
    exact (mul_nonneg_iff_of_pos_right (div_pos_of_neg_of_neg hx.2 h)).1 this
  · exact h0.ge
  · have hsub : Icc 0 u ⊆ Ioo (-η) η := fun x hx =>
      ⟨by linarith [hu.1, hu.2, hx.1], by linarith [hu.2, hx.2]⟩
    obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f h
      (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
      fun y hy => (hf y (hsub (Ioo_subset_Icc_self hy))).differentiableWithinAt
    have := hd x (hsub (Ioo_subset_Icc_self hx))
    rw [e, h0] at this
    have h1 : x * ((f u - 0) / (u - 0)) = f u * (x / u) := by field_simp; ring
    rw [h1] at this
    exact (mul_nonneg_iff_of_pos_right (div_pos hx.1 h)).1 this

/-- The coordinates of an upright finger with level `h`, height `τ` above `P` and turn `g`. -/
def fingerCurve (h g τ : ℝ → ℝ) (P : ℂ) (u : ℝ) : (ℝ × ℂ) × (ℝ × ℂ) :=
  ((h u, P + τ u • Complex.I + g u • (1 - Complex.I)), (0, Complex.I))

/-- The level falls and rises through the centre towards the side of `a`, and the turn has the
sign of `m` times the time. -/
structure IsFingerProfile (η a m : ℝ) (h g τ : ℝ → ℝ) : Prop where
  contDiff_level : ContDiff ℝ ∞ h
  contDiff_turn : ContDiff ℝ ∞ g
  contDiff_height : ContDiff ℝ ∞ τ
  slope : ∀ u ∈ Ioo (-η) η, u ≠ 0 → 0 < a * u * deriv h u
  slope_zero : deriv h 0 = 0
  side : ∀ u ∈ Ioo (-η) η, u ≠ 0 → 0 < m * u * g u
  turn_zero : g 0 = 0
  cross : 0 < m * deriv g 0

namespace IsFingerProfile

variable {η a m : ℝ} {h g τ h' g' τ' : ℝ → ℝ} (H : IsFingerProfile η a m h g τ) {P : ℂ}
include H

/-- Mixtures of profiles are profiles. -/
lemma mix (H' : IsFingerProfile η a m h' g' τ') {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsFingerProfile η a m (fun u => (1 - l) * h u + l * h' u)
      (fun u => (1 - l) * g u + l * g' u) fun u => (1 - l) * τ u + l * τ' u := by
  have hd : ∀ {f f' : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ f' → ∀ u,
      deriv (fun u => (1 - l) * f u + l * f' u) u = (1 - l) * deriv f u + l * deriv f' u :=
    fun hf hf' u => (((hf.differentiable (by simp) u).hasDerivAt.const_mul _).add
      ((hf'.differentiable (by simp) u).hasDerivAt.const_mul _)).deriv
  have hpos : ∀ {x x' : ℝ}, 0 < x → 0 < x' → 0 < (1 - l) * x + l * x' := fun hx hx' => by
    rcases hl.1.eq_or_lt with rfl | h0
    · simpa using hx
    · have := mul_pos h0 hx'
      nlinarith [hl.2]
  refine ⟨(contDiff_const.mul H.contDiff_level).add (contDiff_const.mul H'.contDiff_level),
    (contDiff_const.mul H.contDiff_turn).add (contDiff_const.mul H'.contDiff_turn),
    (contDiff_const.mul H.contDiff_height).add (contDiff_const.mul H'.contDiff_height),
    fun u hu h0 => ?_, ?_, fun u hu h0 => ?_, by simp [H.turn_zero, H'.turn_zero], ?_⟩
  · rw [hd H.contDiff_level H'.contDiff_level]
    linarith [hpos (H.slope u hu h0) (H'.slope u hu h0)]
  · rw [hd H.contDiff_level H'.contDiff_level, H.slope_zero, H'.slope_zero]
    ring
  · linarith [hpos (H.side u hu h0) (H'.side u hu h0)]
  · rw [hd H.contDiff_turn H'.contDiff_turn]
    linarith [hpos H.cross H'.cross]

/-- A finger is smooth. -/
lemma contDiff_curve : ContDiff ℝ ∞ (fingerCurve h g τ P) :=
  (H.contDiff_level.prodMk ((contDiff_const.add (H.contDiff_height.smul contDiff_const)).add
    (H.contDiff_turn.smul contDiff_const))).prodMk contDiff_const

/-- A finger does not meet itself. -/
lemma injOn_curve : InjOn (fun u => (fingerCurve h g τ P u).1) (Ioo (-η) η) := by
  intro u hu u' hu' e
  have eh : h u = h u' := congrArg Prod.fst e
  have eg : g u = g u' := by
    have := congrArg (fun p => p.2.re) e
    simpa [fingerCurve] using this
  have hside : ∀ x ∈ Ioo (-η) η, g x = 0 → x = 0 := fun x hx h0 => by_contra fun hne => by
    simpa [h0] using H.side x hx hne
  by_contra hne
  wlog hlt : u < u' generalizing u u'
  · exact this hu' hu e.symm eh.symm eg.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hcases : u' ≤ 0 ∨ 0 ≤ u := by
    by_contra! hc
    have h₁ := H.side u hu hc.2.ne
    have h₂ := H.side u' hu' hc.1.ne'
    rw [← eg] at h₂
    nlinarith [mul_pos (mul_pos h₁ h₂) (neg_pos.2 hc.2), sq_nonneg (m * g u)]
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_zero hlt
    (H.contDiff_level.continuous.continuousOn) eh
  have hx0 : x ≠ 0 := by rcases hcases with hc | hc <;> intro h0 <;> linarith [hx.1, hx.2]
  simpa [he] using H.slope x ⟨hu.1.trans hx.1, hx.2.trans hu'.2⟩ hx0

/-- A finger is framed transversally. -/
lemma independent_curve {u : ℝ} (hu : u ∈ Ioo (-η) η) : LinearIndependent ℝ
    ![deriv (fun x => (fingerCurve h g τ P x).1) u, (fingerCurve h g τ P u).2] := by
  have hd : HasDerivAt (fun x => (fingerCurve h g τ P x).1)
      (deriv h u, deriv τ u • Complex.I + deriv g u • (1 - Complex.I)) u :=
    (H.contDiff_level.differentiable (by simp) u).hasDerivAt.prodMk
      ((((H.contDiff_height.differentiable (by simp) u).hasDerivAt.smul_const Complex.I).const_add
        P).add ((H.contDiff_turn.differentiable (by simp) u).hasDerivAt.smul_const _))
  rw [hd.deriv]
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₁ : s * deriv h u = 0 := by simpa [fingerCurve] using congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  obtain rfl : s = 0 := by
    rcases eq_or_ne u 0 with rfl | h0
    · have h₃ : s * deriv g 0 = 0 := by simpa [fingerCurve] using congrArg Complex.re h₂
      exact (mul_eq_zero.1 h₃).resolve_right fun hg => by simpa [hg] using H.cross
    · exact (mul_eq_zero.1 h₁).resolve_right fun hh => by simpa [hh] using H.slope u hu h0
  exact ⟨rfl, by simpa [fingerCurve] using congrArg Complex.im h₂⟩

omit H in
/-- A mixture of fingers is the finger of the mixed profile. -/
lemma mix_curve (l u : ℝ) :
    (1 - l) • fingerCurve h g τ P u + l • fingerCurve h' g' τ' P u =
      fingerCurve (fun u => (1 - l) * h u + l * h' u) (fun u => (1 - l) * g u + l * g' u)
        (fun u => (1 - l) * τ u + l * τ' u) P u := by
  simp only [fingerCurve, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (by simp) ?_) <;> module

end IsFingerProfile

end Canon.Skein
