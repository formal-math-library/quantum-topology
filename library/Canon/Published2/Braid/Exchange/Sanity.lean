import Canon.Published2.Braid.Exchange
import Canon.Braid.PlaneConfiguration

/-!
# Tests for the exchange of two points of the plane

* The motion begins at the given points and ends with two of them exchanged; their midpoint and
  their distance do not change, and the other points do not move.
* The sense of the turn: of the points `0` and `1` the first one passes below the second one in a
  counterclockwise exchange, and above it in a clockwise one.
* The points stay distinct if no other point lies on the circle on which the two points turn; a
  third point on this circle is hit.
* The exchange of the neighbours `j` and `j + 1` among the points `1, …, n` is the half twist of the
  braid group.
-/

namespace Published2.Braid.ExchangeSanity

open _root_.Braid (slot halfTwistPoints)

variable {N : ℕ} {z : Fin N → ℂ} {i j k : Fin N} {ε : ℤˣ} {t : ℝ}

/-- The motion begins at the given points. -/
theorem exchange_start : exchange z i j ε 0 = z := by
  ext k
  simp [exchange]

/-- The motion ends with the two points exchanged. -/
theorem exchange_end : exchange z i j ε 1 = z ∘ Equiv.swap i j := by
  have h : Complex.exp (ε * (1 : ℝ) * Real.pi * Complex.I) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  ext k
  rw [exchange, h, Function.comp_apply]
  split_ifs with hk
  · rcases hk with rfl | rfl
    · rw [Equiv.swap_apply_left]
      ring
    · rw [Equiv.swap_apply_right]
      ring
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hk (.inl e)) fun e => hk (.inr e)]

/-- The other points stand still. -/
theorem exchange_of_ne (hi : k ≠ i) (hj : k ≠ j) : exchange z i j ε t k = z k :=
  if_neg (not_or.2 ⟨hi, hj⟩)

/-- The two points stay opposite to each other about their midpoint. -/
theorem exchange_add : exchange z i j ε t i + exchange z i j ε t j = z i + z j := by
  rw [exchange, exchange, if_pos (.inl rfl), if_pos (.inr rfl)]
  ring

/-- The two points keep their distance. -/
theorem norm_exchange_sub_exchange :
    ‖exchange z i j ε t i - exchange z i j ε t j‖ = ‖z i - z j‖ := by
  have h : exchange z i j ε t i - exchange z i j ε t j =
      Complex.exp ((ε * t * Real.pi : ℝ) * Complex.I) * (z i - z j) := by
    rw [exchange, exchange, if_pos (.inl rfl), if_pos (.inr rfl)]
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A point that turns keeps its distance from the midpoint. -/
private theorem norm_exchange_sub (hk : k = i ∨ k = j) :
    ‖exchange z i j ε t k - (z i + z j) / 2‖ = ‖z i - (z i + z j) / 2‖ := by
  have h1 : ‖Complex.exp (ε * t * Real.pi * Complex.I)‖ = 1 := by
    have e : (ε * t * Real.pi * Complex.I : ℂ) = ((ε * t * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖z k - (z i + z j) / 2‖ = ‖z i - (z i + z j) / 2‖ := by
    rcases hk with rfl | rfl
    · rfl
    · rw [← norm_neg]
      congr 1
      ring
  rw [exchange, if_pos hk, add_sub_cancel_left, norm_mul, h1, one_mul, h2]

/-- The points stay distinct if no other point lies on the circle on which the two points turn. -/
theorem exchange_injective (hz : Function.Injective z)
    (h : ∀ k, k ≠ i → k ≠ j → ‖z k - (z i + z j) / 2‖ ≠ ‖z i - (z i + z j) / 2‖) :
    Function.Injective (exchange z i j ε t) := fun k l hkl => by
  by_cases hk : k = i ∨ k = j <;> by_cases hl : l = i ∨ l = j
  · rw [exchange, exchange, if_pos hk, if_pos hl] at hkl
    exact hz (sub_left_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel hkl)))
  · refine absurd ?_ (h l (fun e => hl (.inl e)) fun e => hl (.inr e))
    rw [← norm_exchange_sub (z := z) (ε := ε) (t := t) hk, hkl, exchange, if_neg hl]
  · refine absurd ?_ (h k (fun e => hk (.inl e)) fun e => hk (.inr e))
    rw [← norm_exchange_sub (z := z) (ε := ε) (t := t) hl, ← hkl, exchange, if_neg hk]
  · rw [exchange, exchange, if_neg hk, if_neg hl] at hkl
    exact hz hkl

/-- The two points play the same role. -/
theorem exchange_comm : exchange z i j ε t = exchange z j i ε t := by
  ext k
  simp only [exchange, or_comm, add_comm (z i)]

/-- The motion backwards in time is the exchange in the other sense. -/
theorem exchange_one_sub :
    exchange z i j ε (1 - t) = exchange (z ∘ Equiv.swap i j) i j (-ε) t := by
  have h : Complex.exp (ε * (1 - t : ℝ) * Real.pi * Complex.I) =
      -Complex.exp ((-ε : ℤˣ) * t * Real.pi * Complex.I) := by
    have h1 : Complex.exp (ε * Real.pi * Complex.I) = -1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    have h2 : (ε * (1 - t : ℝ) * Real.pi * Complex.I : ℂ) =
        ε * Real.pi * Complex.I + (-ε : ℤˣ) * t * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_add, h1, neg_one_mul]
  ext k
  rw [exchange, exchange, h, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs with hk
  · rcases hk with rfl | rfl
    · rw [Equiv.swap_apply_left]
      ring
    · rw [Equiv.swap_apply_right]
      ring
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hk (.inl e)) fun e => hk (.inr e)]

/-- After half of the time the two points have made a quarter turn. -/
theorem exchange_half (h : k = i ∨ k = j) : exchange z i j ε (1 / 2) k =
    (z i + z j) / 2 + ε * Complex.I * (z k - (z i + z j) / 2) := by
  have h1 : Complex.exp (ε * (1 / 2 : ℝ) * Real.pi * Complex.I) = ε * Complex.I := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [show ((1 : ℤˣ) * (1 / 2 : ℝ) * Real.pi * Complex.I : ℂ) = Real.pi / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      simp
    · rw [show ((-1 : ℤˣ) * (1 / 2 : ℝ) * Real.pi * Complex.I : ℂ) = -(Real.pi / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      simp
  rw [exchange, if_pos h, h1]

/-- Value. In the counterclockwise exchange of `0` and `1` the first point passes through
`(1 - i) / 2`, below the second one; in the clockwise exchange it passes above. -/
theorem exchange_zero_one :
    exchange ![0, 1] 0 1 1 (1 / 2) 0 = (1 - Complex.I) / 2 ∧
      exchange ![0, 1] 0 1 (-1) (1 / 2) 0 = (1 + Complex.I) / 2 := by
  rw [exchange_half (.inl rfl), exchange_half (.inl rfl)]
  constructor <;> · simp; ring

/-- A third point on the circle is hit: the points `0` and `2` cannot be exchanged by a half turn in
the presence of `1 + i`. -/
theorem not_injective_exchange :
    ¬ Function.Injective (exchange ![0, 2, 1 + Complex.I] 0 1 1 (1 / 2)) := fun h => by
  have h1 : exchange ![0, 2, 1 + Complex.I] 0 1 1 (1 / 2) 1 =
      exchange ![0, 2, 1 + Complex.I] 0 1 1 (1 / 2) 2 := by
    rw [exchange_half (.inr rfl), exchange_of_ne (by decide) (by decide)]
    simp
    ring
  exact absurd (h h1) (by decide)

/-- The exchange of neighbours among the points `1, …, n` is the half twist of the braid group. -/
theorem halfTwistPoints_eq (j : Fin (N - 1)) : halfTwistPoints j t =
    exchange (fun k : Fin N => slot k) ⟨j, by omega⟩ ⟨j + 1, by omega⟩ 1 t := by
  ext k
  simp only [halfTwistPoints, exchange, Fin.ext_iff, slot, Units.val_one, Int.cast_one, one_mul]
  rw [mul_comm (t : ℂ)]
  by_cases h1 : k.val = j.val
  · rw [if_pos h1, if_pos (.inl h1), h1]
    push_cast
    ring
  · by_cases h2 : k.val = j.val + 1
    · rw [if_neg h1, if_pos h2, if_pos (.inr h2), h2]
      push_cast
      ring
    · rw [if_neg h1, if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩)]

end Published2.Braid.ExchangeSanity
