/-
Tests for half twists of the plane.
-/
import Canon.Braid.Homological.HalfTwist
import Canon.Published3.Braid.PlaneHalfTwist
import Canon.Published3.Topology.PlaneHalfTwist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `Published3.TwistProfile` and `Published3.smoothHalfTwist`

* Examples: there is a profile with any two given radii, and the half twist with it lets the ends of
  a segment change places; a twist with other angles is no half twist.
* Properties: the powers of the half twist add up; a half twist has compact support; it turns
  counterclockwise; its square is a full turn on the inner disc and is not the identity; all
  profiles give isotopic twists.
* Links to the library: the half twist `planeHalfTwist`, which is not smooth, and the half twist of
  the unit disc with `n` punctures, which generates the braid group there, agree with a smooth half
  twist of the plane outside a ring around their centre.
-/

namespace Published3

namespace PlaneHalfTwistSanity

open scoped ContDiff Manifold

/-! ### Profiles -/

/-- The profile that falls from `1` to `0` between the radii `r` and `R`. -/
noncomputable def standardProfile (r R : ℝ) (hr : 0 < r) (hR : r < R) : TwistProfile where
  toFun t := Real.smoothTransition ((R - t) / (R - r))
  inner := r
  outer := R
  inner_pos := hr
  contDiff := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  eq_one t ht := Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hR)).2 (by linarith))
  eq_zero t ht := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hR).le)

/-- The inner radius of a profile is smaller than the outer one. -/
theorem inner_lt_outer (ρ : TwistProfile) : ρ.inner < ρ.outer := by
  by_contra h
  have h₁ := ρ.eq_one ρ.inner le_rfl
  rw [ρ.eq_zero ρ.inner (not_lt.1 h)] at h₁
  exact zero_ne_one h₁

/-- At some distance from the centre a half twist turns by a right angle. -/
theorem exists_eq_half (ρ : TwistProfile) : ∃ t, ρ.inner < t ∧ t < ρ.outer ∧ ρ t = 1 / 2 := by
  have h := intermediate_value_Icc' (inner_lt_outer ρ).le ρ.contDiff.continuous.continuousOn
  obtain ⟨t, ht, hρ⟩ := h (show (1 / 2 : ℝ) ∈ Set.Icc (ρ ρ.outer) (ρ ρ.inner) by
    rw [ρ.eq_one _ le_rfl, ρ.eq_zero _ le_rfl]; norm_num)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, hρ⟩
  · rintro rfl
    rw [ρ.eq_one _ le_rfl] at hρ
    norm_num at hρ
  · rintro rfl
    rw [ρ.eq_zero _ le_rfl] at hρ
    norm_num at hρ

/-! ### Values -/

/-- Near its centre the half twist is the point reflection. -/
theorem smoothHalfTwist_of_le (ρ : TwistProfile) (c z : ℂ) (h : ‖z - c‖ ≤ ρ.inner) :
    smoothHalfTwist ρ c 1 z = 2 * c - z := by
  show c + Complex.exp (((1 : ℤ) * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c) = _
  rw [ρ.eq_one _ h, Int.cast_one, one_mul, mul_one, Complex.exp_pi_mul_I]
  ring

/-- Two points change places under the half twist about their midpoint, if the inner disc contains
them. -/
theorem smoothHalfTwist_exchange (ρ : TwistProfile) (p q : ℂ) (h : ‖p - q‖ ≤ 2 * ρ.inner) :
    smoothHalfTwist ρ ((p + q) / 2) 1 p = q ∧ smoothHalfTwist ρ ((p + q) / 2) 1 q = p := by
  have h₁ : ‖p - (p + q) / 2‖ ≤ ρ.inner := by
    rw [show p - (p + q) / 2 = (p - q) / 2 by ring, norm_div, Complex.norm_ofNat]
    linarith
  have h₂ : ‖q - (p + q) / 2‖ ≤ ρ.inner := by
    rw [show q - (p + q) / 2 = -((p - q) / 2) by ring, norm_neg, norm_div, Complex.norm_ofNat]
    linarith
  rw [smoothHalfTwist_of_le _ _ _ h₁, smoothHalfTwist_of_le _ _ _ h₂]
  constructor <;> ring

/-- Far from its centre a twist moves nothing. -/
theorem smoothHalfTwist_of_ge (ρ : TwistProfile) (c z : ℂ) (k : ℤ) (h : ρ.outer ≤ ‖z - c‖) :
    smoothHalfTwist ρ c k z = z := by
  show c + Complex.exp ((k * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c) = z
  simp [ρ.eq_zero _ h]

/-- The half twist is a diffeomorphism with compact support. -/
theorem isCompact_support (ρ : TwistProfile) (c : ℂ) (k : ℤ) :
    IsCompact (closure {z | smoothHalfTwist ρ c k z ≠ z}) := by
  refine (isCompact_closedBall c ρ.outer).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall)
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hz (smoothHalfTwist_of_ge ρ c z k (not_le.1 h).le)

/-- The half twist turns counterclockwise: where it turns by a right angle, a point on the right of
the centre goes to a point above the centre. -/
theorem smoothHalfTwist_of_half (ρ : TwistProfile) (c : ℂ) {t : ℝ} (ht : 0 < t) (h : ρ t = 1 / 2) :
    smoothHalfTwist ρ c 1 (c + t) = c + t * Complex.I := by
  show c + Complex.exp (((1 : ℤ) * Real.pi * ρ ‖c + t - c‖ : ℝ) * Complex.I) * (c + t - c) = _
  have h₁ : ‖c + (t : ℂ) - c‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [h₁, h, add_sub_cancel_left]
  have h₂ : ((((1 : ℤ) : ℝ) * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi / 2 := by push_cast; ring
  rw [h₂, Complex.exp_pi_div_two_mul_I, mul_comm]

/-! ### Powers -/

/-- The power `0` is the identity. -/
theorem smoothHalfTwist_zero (ρ : TwistProfile) (c : ℂ) :
    smoothHalfTwist ρ c 0 = Diffeomorph.refl _ ℂ ∞ := by
  ext z
  show c + Complex.exp (((0 : ℤ) * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c) = z
  simp

/-- The exponents add up when two powers of the half twist are composed, so that the power `k` is
what it is called. -/
theorem smoothHalfTwist_add (ρ : TwistProfile) (c : ℂ) (k l : ℤ) :
    smoothHalfTwist ρ c (k + l) = (smoothHalfTwist ρ c l).trans (smoothHalfTwist ρ c k) := by
  ext z
  have h := ρ.rotate_rotate c (k * Real.pi) (l * Real.pi) z
  rw [← add_mul, ← Int.cast_add] at h
  exact h.symm

/-- The square of the half twist is a full turn on the inner disc. -/
theorem smoothHalfTwist_two_of_le (ρ : TwistProfile) (c z : ℂ) (h : ‖z - c‖ ≤ ρ.inner) :
    smoothHalfTwist ρ c 2 z = z := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, smoothHalfTwist_add]
  show smoothHalfTwist ρ c 1 (smoothHalfTwist ρ c 1 z) = z
  rw [smoothHalfTwist_of_le ρ c z h, smoothHalfTwist_of_le]
  · ring
  · rwa [show 2 * c - z - c = -(z - c) by ring, norm_neg]

/-- The square of the half twist, the Dehn twist about a circle, is not the identity. -/
theorem smoothHalfTwist_two_ne (ρ : TwistProfile) (c : ℂ) :
    smoothHalfTwist ρ c 2 ≠ Diffeomorph.refl _ ℂ ∞ := by
  intro h
  obtain ⟨t, ht, -, hρ⟩ := exists_eq_half ρ
  have h₀ : 0 < t := ρ.inner_pos.trans ht
  have h₁ : smoothHalfTwist ρ c 2 (c + t) = c + t := by rw [h]; rfl
  have h₂ : ρ.rotate c ((2 : ℤ) * Real.pi) (c + t) = c + t := h₁
  have h₃ : ‖c + (t : ℂ) - c‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀]
  rw [TwistProfile.rotate, h₃, hρ, add_sub_cancel_left,
    show ((((2 : ℤ) : ℝ) * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I, add_right_inj] at h₂
  have h₄ : (t : ℂ) = 0 := by linear_combination -h₂ / 2
  exact h₀.ne' (Complex.ofReal_eq_zero.1 h₄)

/-! ### The profile does not matter -/

/-- The profile with the values `(1 - s) * ρ t + s * σ t`. -/
def mix (ρ σ : TwistProfile) (s : ℝ) : TwistProfile where
  toFun t := (1 - s) * ρ t + s * σ t
  inner := min ρ.inner σ.inner
  outer := max ρ.outer σ.outer
  inner_pos := lt_min ρ.inner_pos σ.inner_pos
  contDiff := (contDiff_const.mul ρ.contDiff).add (contDiff_const.mul σ.contDiff)
  eq_one t ht := by
    rw [ρ.eq_one t (ht.trans (min_le_left _ _)), σ.eq_one t (ht.trans (min_le_right _ _))]
    ring
  eq_zero t ht := by
    rw [ρ.eq_zero t ((le_max_left _ _).trans ht), σ.eq_zero t ((le_max_right _ _).trans ht)]
    ring

/-- Two half twists about one centre are smoothly isotopic: they are the ends of a smooth family of
half twists about this centre, each of which exchanges opposite points of one and the same inner
disc and fixes the points outside one and the same outer disc. -/
theorem exists_isotopy (ρ σ : TwistProfile) (c : ℂ) (k : ℤ) :
    ∃ τ : ℝ → TwistProfile, (∀ s, (τ s).inner = min ρ.inner σ.inner) ∧
      (∀ s, (τ s).outer = max ρ.outer σ.outer) ∧
        smoothHalfTwist (τ 0) c k = smoothHalfTwist ρ c k ∧
        smoothHalfTwist (τ 1) c k = smoothHalfTwist σ c k ∧
          ContDiff ℝ ∞ fun p : ℝ × ℂ => smoothHalfTwist (τ p.1) c k p.2 := by
  refine ⟨mix ρ σ, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · ext z
    show c + Complex.exp ((k * Real.pi * ((1 - 0) * ρ ‖z - c‖ + 0 * σ ‖z - c‖) : ℝ) *
      Complex.I) * (z - c) = c + Complex.exp ((k * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c)
    rw [sub_zero, one_mul, zero_mul, add_zero]
  · ext z
    show c + Complex.exp ((k * Real.pi * ((1 - 1) * ρ ‖z - c‖ + 1 * σ ‖z - c‖) : ℝ) *
      Complex.I) * (z - c) = c + Complex.exp ((k * Real.pi * σ ‖z - c‖ : ℝ) * Complex.I) * (z - c)
    rw [sub_self, one_mul, zero_mul, zero_add]
  · show ContDiff ℝ ∞ fun p : ℝ × ℂ => c + Complex.exp ((k * Real.pi *
      ((1 - p.1) * ρ ‖p.2 - c‖ + p.1 * σ ‖p.2 - c‖) : ℝ) * Complex.I) * (p.2 - c)
    have hρ := (ρ.contDiff_norm_sub c).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
    have hσ := (σ.contDiff_norm_sub c).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
    exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (((contDiff_const.sub contDiff_fst).mul hρ).add (contDiff_fst.mul hσ)))).mul
        contDiff_const).cexp.mul (contDiff_snd.sub contDiff_const))

/-! ### The half twists that are not smooth -/

/-- The half twist `planeHalfTwist`, whose angle falls affinely with the distance, agrees with a
smooth one outside the ring in which the angle falls. -/
theorem planeHalfTwist_eq (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ)
    (hz : ‖z - c‖ ≤ r / 2 ∨ r ≤ ‖z - c‖) :
    planeHalfTwist c r z =
      smoothHalfTwist (standardProfile (r / 2) r (half_pos hr) (half_lt_self hr)) c 1 z := by
  show DiscTwist.rotate c r Real.pi z = _
  rcases hz with h | h
  · rw [smoothHalfTwist_of_le _ _ _ h, DiscTwist.rotate_pi_of_le_half hr h]
  · rw [smoothHalfTwist_of_ge _ _ _ _ h, DiscTwist.rotate_of_le hr _ h]

/-! ### The half twists of the unit disc with punctures -/

/-- The half twist of the unit disc that exchanges the punctures `i` and `i + 1` agrees with the
half twist of the plane about the midpoint of these punctures, outside the ring between the disc
that contains them and the circle through the next punctures. -/
theorem halfTwist_eq (n : ℕ) (i : Fin (n - 1)) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ) - Braid.standardMid n i‖ ≤ 1 / (n + 1) ∨
      2 / (n + 1) ≤ ‖(z : ℂ) - Braid.standardMid n i‖) :
    ((Braid.halfTwist n i).1 z : ℂ) =
      smoothHalfTwist (standardProfile (1 / (n + 1)) (2 / (n + 1)) (by positivity)
        (div_lt_div_of_pos_right one_lt_two (by positivity))) (Braid.standardMid n i) 1 z := by
  have hr : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  show DiscTwist.rotate (Braid.standardMid n i) (2 / ((n : ℝ) + 1)) Real.pi z = _
  rcases hz with h | h
  · rw [smoothHalfTwist_of_le _ _ _ h, DiscTwist.rotate_pi_of_le_half hr]
    rwa [div_right_comm, div_self two_ne_zero]
  · rw [smoothHalfTwist_of_ge _ _ _ _ h, DiscTwist.rotate_of_le hr _ h]

end PlaneHalfTwistSanity

end Published3
