import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerRate
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.LobPair
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SineFactor

/-!
# The interpolated weights of the twist knots

The sum of a twist knot has an outer colour `u` and two inner colours, which differ by `2 N τ`.
Its weights are interpolated by a function of the complex variables `u`, `τ` of exponential rate
`innerRate u + lobPair (π/4 - π u/2) (π τ) / π`.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.innerTerm`: the weights.
* `KashaevVolumeConjecture.TwistKnots.innerExponent`: their exponent.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_norm_innerExponent_sub_le`: the rate, up to `O(1)`.
-/

noncomputable section

open Complex Set Filter Topology
open WRT.FigureEightAsymptotics (factor factorExponent factor_eq lob lobDeriv)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ} {u τ : ℂ}

/-- The angle of the inner colours when they are equal. -/
def innerAngle (N : ℕ) (u : ℂ) : ℂ := π / 4 - π * u / 2 + π / 4 / N

/-- The weight with outer colour `u` and difference `τ` of the inner colours. -/
def innerTerm (N : ℕ) (u τ : ℂ) : ℂ :=
  factor (2 * N) (π / 2 + π * u) *
    (factor (2 * N) (innerAngle N u + π * τ) * factor (2 * N) (innerAngle N u - π * τ)) ^ 2

/-- The exponent of the weight. -/
def innerExponent (N : ℕ) (u τ : ℂ) : ℂ :=
  factorExponent (2 * N) (π / 2 + π * u) +
    2 * (factorExponent (2 * N) (innerAngle N u + π * τ) +
      factorExponent (2 * N) (innerAngle N u - π * τ))

/-- The weight is a power of `N` times the exponential of the exponent. -/
theorem innerTerm_eq (N : ℕ) (u τ : ℂ) :
    innerTerm N u τ = ((√(2 / ((2 * N : ℕ) : ℝ)) : ℝ) : ℂ) ^ 5 * cexp (innerExponent N u τ) := by
  simp only [innerTerm, innerExponent, factor_eq, exp_add, two_mul (_ + _ : ℂ)]
  ring

/-- The box in which the angles lie. -/
def angleBox (M : ℝ) : Set ℂ := Icc (π / 200) (199 * π / 200) ×ℂ Icc (-M) M

/-- The box is compact. -/
theorem isCompact_angleBox (M : ℝ) : IsCompact (angleBox M) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- The box lies in the strip. -/
theorem angleBox_subset (M : ℝ) : angleBox M ⊆ angleStrip := fun z hz => by
  have hπ := Real.pi_pos
  have := (mem_reProdIm.1 hz).1
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The angles of the weights lie in a box. -/
theorem angles_mem {M : ℝ} (hN : 2 ≤ N) (hu : |u.re| ≤ 13 / 50) (hu' : |u.im| ≤ M)
    (hτ : |τ.re| ≤ 23 / 200) (hτ' : |τ.im| ≤ M) :
    π / 2 + π * u ∈ angleBox (2 * π * M) ∧ innerAngle N u ∈ angleBox (2 * π * M) ∧
      innerAngle N u + π * τ ∈ angleBox (2 * π * M) ∧
        innerAngle N u - π * τ ∈ angleBox (2 * π * M) := by
  have hπ := Real.pi_pos
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : 0 ≤ M := (abs_nonneg _).trans hu'
  rw [abs_le] at hu hu' hτ hτ'
  have h1 : 0 ≤ π / 4 / N := by positivity
  have h2 : π / 4 / N ≤ π / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hre : (innerAngle N u).re = π / 4 - π * u.re / 2 + π / 4 / N := by
    simp [innerAngle, div_natCast_re]
  have him : (innerAngle N u).im = -(π * u.im / 2) := by
    simp [innerAngle, div_natCast_im]
  simp only [angleBox, mem_reProdIm, add_re, sub_re, add_im, sub_im, hre, him, re_ofReal_mul,
    im_ofReal_mul, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, mem_Icc]
  have a1 := mul_le_mul_of_nonneg_left hu.1 hπ.le
  have a2 := mul_le_mul_of_nonneg_left hu.2 hπ.le
  have a3 := mul_le_mul_of_nonneg_left hτ.1 hπ.le
  have a4 := mul_le_mul_of_nonneg_left hτ.2 hπ.le
  have a5 := mul_le_mul_of_nonneg_left hu'.1 hπ.le
  have a6 := mul_le_mul_of_nonneg_left hu'.2 hπ.le
  have a7 := mul_le_mul_of_nonneg_left hτ'.1 hπ.le
  have a8 := mul_le_mul_of_nonneg_left hτ'.2 hπ.le
  have a9 := mul_nonneg hπ.le hM
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith

/-- **The rate of the weights**, uniformly up to `O(1 / N)`. -/
theorem exists_norm_innerExponent_sub_le (M : ℝ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ u τ : ℂ, |u.re| ≤ 13 / 50 → |u.im| ≤ M → |τ.re| ≤ 23 / 200 →
      |τ.im| ≤ M → ‖innerExponent N u τ - (N * innerRate u +
        N * lobPair (innerAngle N u) (π * τ) / π +
          2 * (N * (lob (innerAngle N u) - lob (π / 4 - π * u / 2))) / π)‖ ≤ C / N := by
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨C, hC⟩ := exists_norm_factorExponent_sub_le (isCompact_angleBox (2 * π * M))
    (angleBox_subset _)
  refine ⟨5 * C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with N hN hN2 u τ hu hu' hτ hτ'
  obtain ⟨h1, -, h2, h3⟩ := angles_mem hN2 hu hu' hτ hτ'
  have hrate := innerRate_eq (u := u)
    ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
  have e : innerExponent N u τ - (N * innerRate u +
        N * lobPair (innerAngle N u) (π * τ) / π +
          2 * (N * (lob (innerAngle N u) - lob (π / 4 - π * u / 2))) / π) =
      (factorExponent (2 * N) (π / 2 + π * u) - N * lob (π / 2 + π * u) / (2 * π)) +
        2 * ((factorExponent (2 * N) (innerAngle N u + π * τ) -
            N * lob (innerAngle N u + π * τ) / (2 * π)) +
          (factorExponent (2 * N) (innerAngle N u - π * τ) -
            N * lob (innerAngle N u - π * τ) / (2 * π))) := by
    rw [← hrate, innerExponent, lobPair]
    field_simp
    ring
  rw [e]
  refine (norm_add_le_of_le (hN _ h1) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le_of_le (hN _ h2) (hN _ h3))
      (norm_nonneg _)))).trans_eq ?_
  rw [norm_ofNat]
  ring

/-- The derivative of the weight in the outer colour. -/
def innerDeriv (N : ℕ) (u τ : ℂ) : ℂ :=
  innerTerm N u τ * (π * (deriv (factorExponent (2 * N)) (π / 2 + π * u) -
    deriv (factorExponent (2 * N)) (innerAngle N u + π * τ) -
      deriv (factorExponent (2 * N)) (innerAngle N u - π * τ)))

/-- The derivative of the weight in the outer colour. -/
theorem hasDerivAt_innerTerm (hN : 2 ≤ N) (h₀ : π / 2 + π * u ∈ angleStrip)
    (h₁ : innerAngle N u + π * τ ∈ angleStrip) (h₂ : innerAngle N u - π * τ ∈ angleStrip) :
    HasDerivAt (fun u => innerTerm N u τ) (innerDeriv N u τ) u := by
  have hr : 2 ≤ 2 * N := by omega
  have ha : HasDerivAt (fun u : ℂ => (π : ℂ) / 2 + π * u) π u := by
    simpa using ((hasDerivAt_id u).const_mul (π : ℂ)).const_add (π / 2 : ℂ)
  have hb : HasDerivAt (innerAngle N) (-(π / 2)) u :=
    (((((hasDerivAt_id u).const_mul (π : ℂ)).div_const 2).const_sub (π / 4 : ℂ)).add_const
      (π / 4 / N : ℂ)).congr_deriv (by simp)
  refine ((((hasDerivAt_factor hr h₀).comp u ha).mul
    ((((hasDerivAt_factor hr h₁).comp u (hb.add_const (π * τ))).mul
      ((hasDerivAt_factor hr h₂).comp u (hb.sub_const (π * τ)))).pow 2)).congr_deriv ?_ :)
  simp only [innerDeriv, innerTerm, Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

end KashaevVolumeConjecture.TwistKnots
