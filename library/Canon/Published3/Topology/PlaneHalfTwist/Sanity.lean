import Canon.Published3.Topology.PlaneHalfTwist
import Canon.Braid.Homological.HalfTwist

/-!
# Tests for the half twists of the plane
-/

namespace Published3.planeHalfTwist.Sanity

open Real

variable {c : ℂ} {ρ : ℝ}

/-- On the inner disc the half twist is the point reflection in the centre. -/
theorem apply_of_le_half (hρ : 0 < ρ) {z : ℂ} (h : ‖z - c‖ ≤ ρ / 2) :
    planeHalfTwist c ρ z = 2 * c - z :=
  DiscTwist.rotate_pi_of_le_half hρ h

/-- Outside the outer disc the half twist is the identity. -/
theorem apply_of_le (hρ : 0 < ρ) {z : ℂ} (h : ρ ≤ ‖z - c‖) : planeHalfTwist c ρ z = z :=
  DiscTwist.rotate_of_le hρ π h

/-- Radii outside the range: with the radius `0` nothing moves, and with a negative radius the whole
plane is turned. -/
theorem apply_of_nonpos (c z : ℂ) :
    planeHalfTwist c 0 z = z ∧ ∀ ρ < 0, planeHalfTwist c ρ z = 2 * c - z := by
  refine ⟨?_, fun ρ hρ => ?_⟩
  · change DiscTwist.rotate c 0 π z = z
    simp [DiscTwist.rotate, DiscTwist.profile]
  · change DiscTwist.rotate c ρ π z = 2 * c - z
    have h : DiscTwist.profile ρ ‖z - c‖ = 1 := by
      have h1 : 1 ≤ 2 * (ρ - ‖z - c‖) / ρ := by
        rw [le_div_iff_of_neg hρ]
        linarith [norm_nonneg (z - c)]
      rw [DiscTwist.profile, min_eq_left h1, max_eq_right zero_le_one]
    rw [DiscTwist.rotate, h, mul_one, Complex.exp_pi_mul_I]
    ring

/-- The half twist exchanges two points whose midpoint is the centre and whose distance is at most
the radius. -/
theorem exchanges (hρ : 0 < ρ) {a b : ℂ} (hc : a + b = 2 * c) (h : ‖a - b‖ ≤ ρ) :
    planeHalfTwist c ρ a = b ∧ planeHalfTwist c ρ b = a := by
  have h1 : ‖a - c‖ ≤ ρ / 2 := by
    have : a - c = (a - b) / 2 := by linear_combination (1 / 2 : ℂ) * hc
    rw [this, norm_div, Complex.norm_ofNat]
    linarith
  have h2 : ‖b - c‖ ≤ ρ / 2 := by
    have : b - c = -(a - c) := by linear_combination hc
    rwa [this, norm_neg]
  rw [apply_of_le_half hρ h1, apply_of_le_half hρ h2, ← hc]
  exact ⟨by ring, by ring⟩

/-- Half way between the two radii the angle is a quarter turn, counterclockwise: for the centre `0`
and the radius `4` the point `3` goes to `3 i`. -/
theorem apply_three : planeHalfTwist 0 4 3 = 3 * Complex.I := by
  change DiscTwist.rotate 0 4 π 3 = _
  have h : ‖(3 : ℂ) - 0‖ = 3 := by norm_num
  rw [DiscTwist.rotate, h, DiscTwist.profile_of_le_of_le (by norm_num) (by norm_num) (by norm_num)]
  have h2 : ((π * (2 * (4 - 3) / 4) : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_pi_div_two_mul_I]
  ring

/-- Every circle about the centre is mapped to itself. -/
theorem norm_sub (z : ℂ) : ‖planeHalfTwist c ρ z - c‖ = ‖z - c‖ :=
  DiscTwist.norm_rotate_sub c ρ π z

/-- The square of the half twist is the full twist, which turns the inner disc once round. -/
theorem apply_apply (z : ℂ) :
    planeHalfTwist c ρ (planeHalfTwist c ρ z) = DiscTwist.rotate c ρ (2 * π) z := by
  refine (DiscTwist.rotate_rotate c ρ π π z).trans ?_
  rw [two_mul]

/-- Followed by the half turn of the whole plane, the half twist with the centre `0` is the identity
on the inner disc and the half turn outside the outer disc. -/
theorem neg_apply (hρ : 0 < ρ) (z : ℂ) :
    (‖z‖ ≤ ρ / 2 → -planeHalfTwist 0 ρ z = z) ∧ (ρ ≤ ‖z‖ → -planeHalfTwist 0 ρ z = -z) := by
  constructor
  · intro h
    rw [apply_of_le_half hρ (by rwa [sub_zero])]
    ring
  · intro h
    rw [apply_of_le hρ (by rwa [sub_zero])]

/-- **The generators of the braid group.** The half twist of the disc with `n` punctures that
exchanges two neighbouring ones is the half twist of the plane about their midpoint. -/
theorem coe_halfTwist (n : ℕ) (i : Fin (n - 1)) (z : Metric.closedBall (0 : ℂ) 1) :
    (((Braid.halfTwist n i).1 z : Metric.closedBall (0 : ℂ) 1) : ℂ) =
      planeHalfTwist (Braid.standardMid n i) (2 / (n + 1)) z :=
  rfl

end Published3.planeHalfTwist.Sanity
