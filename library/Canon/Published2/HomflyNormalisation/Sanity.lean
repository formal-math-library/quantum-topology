import Canon.Published2.HomflyClosure
import Canon.Published2.HomflyNormalisation

/-!
# Tests for the parameters of the HOMFLY polynomial

The relations say that adding a strand with a crossing of either sign does not change the normalised
trace.  Over a field they give the value of the circle in the HOMFLY skein of the plane.
-/

namespace Published2.HomflyNormalisation.Sanity

section Ring

variable {R : Type*} [CommRing R] {s v : Rˣ} {δ ζ : R}

/-- The Markov property.  The generator `σ i` of the braid group acts as `v s⁻¹ T i`, and the
inverse of `T i` is `s⁻² (T i - (s ^ 2 - 1))`.  A further strand with a crossing multiplies the
trace by `δ` times the value of the trace at the crossing, and this factor is `1` for both signs of
the crossing. -/
theorem isHomflyParameter_iff_stabilisation (hv : IsUnit (1 - (v : R) ^ 2)) :
    IsHomflyParameter s v δ ζ ↔
      δ * (v * ↑s⁻¹ * ζ) = 1 ∧ δ * (↑v⁻¹ * s * (↑s⁻¹ ^ 2 * (ζ - ((s : R) ^ 2 - 1)))) = 1 := by
  have h1 : (s : R) * ↑s⁻¹ = 1 := s.mul_inv
  have h2 : (v : R) * ↑v⁻¹ = 1 := v.mul_inv
  constructor
  · rintro ⟨hc, ht, -⟩
    constructor
    · refine hv.mul_left_cancel ?_
      linear_combination δ * v * ↑s⁻¹ * ht + v * hc + (δ * v * s) * h1 + h2
    · refine hv.mul_left_cancel ?_
      linear_combination δ * ↑v⁻¹ * s * ↑s⁻¹ ^ 2 * ht + ↑v⁻¹ * v ^ 2 * hc +
        δ * ↑v⁻¹ * v ^ 2 * (s * (s * ↑s⁻¹ + 1) - ↑s⁻¹) * h1 + (v * ↑v⁻¹ + 1 - v ^ 2) * h2
  · rintro ⟨e1, e2⟩
    have hA : (v : R) * ζ = ↑v⁻¹ * (ζ - ((s : R) ^ 2 - 1)) := by
      linear_combination -(v * ζ - ↑v⁻¹ * (ζ - ((s : R) ^ 2 - 1))) * e1 +
        v * ζ * (e1 - e2 + δ * ↑v⁻¹ * (ζ - ((s : R) ^ 2 - 1)) * ↑s⁻¹ * h1)
    have ht : (1 - (v : R) ^ 2) * ζ = -(1 - (s : R) ^ 2) := by
      linear_combination -v * hA - (ζ - ((s : R) ^ 2 - 1)) * h2
    refine ⟨?_, ht, hv⟩
    linear_combination -δ * s * h1 - δ * ↑s⁻¹ * ht + (1 - (v : R) ^ 2) * ↑v⁻¹ * e1 -
      ((1 - (v : R) ^ 2) * δ * ζ * ↑s⁻¹ + v) * h2

/-- The variables determine the two values. -/
theorem eq_of_isHomflyParameter {δ' ζ' : R} (h : IsHomflyParameter s v δ ζ)
    (h' : IsHomflyParameter s v δ' ζ') : δ = δ' ∧ ζ = ζ' := by
  have hs : IsUnit ((s : R) - ↑s⁻¹) := by
    refine isUnit_of_mul_isUnit_left (y := δ) ?_
    rw [h.circle, show (↑v⁻¹ : R) - v = ↑v⁻¹ * (1 - (v : R) ^ 2) by
      linear_combination (v : R) * v.inv_mul]
    exact v⁻¹.isUnit.mul h.isUnit
  exact ⟨hs.mul_left_cancel (h.circle.trans h'.circle.symm),
    h.isUnit.mul_left_cancel (h.parameter.trans h'.parameter.symm)⟩

end Ring

/-- Over a field the relations give the value of the circle in the skein of the plane, and the value
of the trace by which a positive kink is a factor. -/
theorem isHomflyParameter_iff {K : Type*} [Field K] {s v : Kˣ} {δ ζ : K}
    (hs : (s : K) - (s : K)⁻¹ ≠ 0) (hv : 1 - (v : K) ^ 2 ≠ 0) : IsHomflyParameter s v δ ζ ↔
      δ = HomflyClosure.circleValue v s ∧ ζ = s * (v : K)⁻¹ / HomflyClosure.circleValue v s := by
  have hv0 := v.ne_zero
  have hs0 := s.ne_zero
  have key : IsHomflyParameter s v (HomflyClosure.circleValue v s)
      (s * (v : K)⁻¹ / HomflyClosure.circleValue v s) := by
    refine ⟨?_, ?_, isUnit_iff_ne_zero.2 hv⟩
    · rw [HomflyClosure.circleValue, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        mul_div_cancel₀ _ hs]
    · rw [HomflyClosure.circleValue]
      field_simp
      ring
  refine ⟨fun h => eq_of_isHomflyParameter h key, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact key

/-- An example: for `s = 2` and `v = 3` the circle has the value `-16 / 9`, and the trace the
parameter `-3 / 8`. -/
theorem isHomflyParameter_two_three : IsHomflyParameter (Units.mk0 (2 : ℚ) two_ne_zero)
    (Units.mk0 (3 : ℚ) three_ne_zero) (-16 / 9) (-3 / 8) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end Published2.HomflyNormalisation.Sanity
