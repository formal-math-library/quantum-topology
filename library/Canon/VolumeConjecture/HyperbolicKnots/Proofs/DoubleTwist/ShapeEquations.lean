import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeMatrices

/-!
# The equations of the shapes of a double twist knot

In the group of a hyperbolic double twist knot let `X` be the meridian, `V` the element round the
first band, `W` the element round the second band and `B = W ^ (-n)`.  If `V` fixes `∞`, `W` fixes
`0` and `X` fixes `1`, then `s = B 1` and the eigenvalue `s * t` of `V` satisfy the equations of
both bands, because `V` is a commutator of `X` and `B`, and `W` one of `X` and a power of `V`.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_isShapePair_even`
* `KashaevVolumeConjecture.DoubleTwist.exists_isShapePair_odd`
-/

noncomputable section

open Hyperbolic
open scoped MatrixGroups

namespace KashaevVolumeConjecture.DoubleTwist

variable {s t p τ c : ℂ} {A B V W : SL(2, ℂ)} {μ : ℂˣ}

/-- The shapes of a matrix that fixes `0` and whose commutator with a parabolic matrix that fixes
`1` fixes `∞`. -/
theorem exists_shape_of_commutator (hτ : τ ≠ 0) (hB : B 0 1 = 0)
    (hV : (parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹) 1 0 = 0)
    (h0 : B 1 0 + B 1 1 ≠ 0) (h1 : B 0 0 ≠ B 1 0 + B 1 1) :
    ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ s - 1 ≠ 0 ∧ B 0 0 ^ 2 * t = s ∧ τ = (s * t - 1) / (s - 1) ∧
      B.1 = !![B 0 0, 0; (1 - t) / (B 0 0 * t), (B 0 0)⁻¹] := by
  have hdet := B.2
  rw [Matrix.det_fin_two, hB, zero_mul, sub_zero] at hdet
  obtain ⟨p, hp⟩ : ∃ p, B 0 0 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, B 1 0 + B 1 1 = q := ⟨_, rfl⟩
  have h11 : B 1 1 = p⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hp]; exact hdet)
  have hp0 : p ≠ 0 := by
    rw [← hp]
    exact left_ne_zero_of_mul_eq_one hdet
  have h10 : B 1 0 = q - p⁻¹ := by rw [← hq, h11, add_sub_cancel_right]
  have hB' : B.1 = !![p, 0; q - p⁻¹, p⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hp, hB, h10, h11]
  rw [hq] at h0 h1
  rw [hp] at h1 ⊢
  have hpq : p - q ≠ 0 := sub_ne_zero.2 h1
  have e : τ * (q * (p - q)) = 1 - q ^ 2 := by
    have h : (parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹).1 1 0 = 0 := hV
    rw [parabolicMatrix_inv] at h
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hB',
      Matrix.adjugate_fin_two_of, coe_parabolicMatrix_one, Matrix.mul_fin_two] at h
    simp at h
    field_simp at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp0) hτ) ?_
    linear_combination -h
  refine ⟨p / q, (p * q)⁻¹, div_ne_zero hp0 h0, inv_ne_zero (mul_ne_zero hp0 h0), ?_, ?_, ?_, ?_⟩
  · rw [div_sub_one h0]
    exact div_ne_zero hpq h0
  · field_simp
  · rw [div_sub_one h0, eq_div_iff (div_ne_zero hpq h0)]
    field_simp
    linear_combination e
  · rw [hB']
    congr 3
    field_simp

/-- The commutator has the eigenvalue `s * t`. -/
theorem coe_commutator_eq (hs : s ≠ 0) (hs1 : s - 1 ≠ 0) (ht : t ≠ 0) (hp : p ^ 2 * t = s)
    (hB : B.1 = !![p, 0; (1 - t) / (p * t), p⁻¹]) :
    (parabolicMatrix 1 ((s * t - 1) / (s - 1)) * B *
      (parabolicMatrix 1 ((s * t - 1) / (s - 1)))⁻¹ * B⁻¹).1 =
        !![(s * t)⁻¹, (t + 1) * (s * t - 1) / t; 0, s * t] := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hs (by rw [← hp]; ring)
  rw [parabolicMatrix_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hB,
    Matrix.adjugate_fin_two_of, coe_parabolicMatrix_one, Matrix.mul_fin_two]
  subst hp
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The axis of the commutator. -/
theorem eq_upperAxis (ht : t ≠ 0) (hs : s ≠ 0) (hst : 1 + s * t ≠ 0) (hμ : (μ : ℂ) = s * t)
    (hV : V.1 = !![(s * t)⁻¹, (t + 1) * (s * t - 1) / t; 0, s * t]) :
    V = upperAxis (s * (1 + t) / (1 + s * t)) μ := by
  refine Subtype.ext (hV.trans ?_)
  show _ = !![(μ : ℂ)⁻¹, (μ - (μ : ℂ)⁻¹) * (s * (1 + t) / (1 + s * t)); 0, μ]
  have h : (s * t - (s * t)⁻¹) * (s * (1 + t) / (1 + s * t)) = (t + 1) * (s * t - 1) / t := by
    rw [mul_div_assoc', div_eq_iff hst]
    field_simp
    ring
  rw [hμ, h]

/-- The second element for an even first band. -/
theorem second_even_apply {α : ℂˣ} (hs1 : s - 1 ≠ 0) (hst : 1 + s * t ≠ 0) :
    (upperAxis (s * (1 + t) / (1 + s * t)) α * (parabolicMatrix 1 ((s * t - 1) / (s - 1)))⁻¹ *
      (upperAxis (s * (1 + t) / (1 + s * t)) α)⁻¹ *
        parabolicMatrix 1 ((s * t - 1) / (s - 1))) 0 1 =
      s * (s * t - 1) * ((α : ℂ) ^ 2 - 1) *
        ((s - 1) * (t - 1) + (α : ℂ) ^ 2 * ((s + 1) * (t + 1))) /
          ((s - 1) * (α : ℂ) ^ 2 * (1 + s * t) ^ 2) := by
  have hα : (α : ℂ) ≠ 0 := α.ne_zero
  have hA : (upperAxis (s * (1 + t) / (1 + s * t)) α).1 =
    !![(α : ℂ)⁻¹, (α - (α : ℂ)⁻¹) * (s * (1 + t) / (1 + s * t)); 0, α] := rfl
  rw [parabolicMatrix_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hA,
    Matrix.adjugate_fin_two_of, coe_parabolicMatrix_one, Matrix.mul_fin_two]
  simp
  field_simp
  ring

/-- The second element for an odd first band. -/
theorem second_odd_apply {α : ℂˣ} (hs : s ≠ 0) (ht : t ≠ 0) (hs1 : s - 1 ≠ 0) (hst : 1 + s * t ≠ 0)
    (hμ : (μ : ℂ) = s * t) :
    (upperAxis (s * (1 + t) / (1 + s * t)) α * parabolicMatrix 1 ((s * t - 1) / (s - 1)) *
      (upperAxis (s * (1 + t) / (1 + s * t)) (α * μ))⁻¹ *
        parabolicMatrix 1 ((s * t - 1) / (s - 1))) 0 1 =
      (s * t - 1) * (1 + (α : ℂ) ^ 2 * (s * t)) *
        ((s - 1) * (t - 1) - (α : ℂ) ^ 2 * (s * t * ((s + 1) * (t + 1)))) /
          ((s - 1) * (α : ℂ) ^ 2 * (1 + s * t) ^ 2 * t) := by
  have hα : (α : ℂ) ≠ 0 := α.ne_zero
  have hA : ∀ β : ℂˣ, (upperAxis (s * (1 + t) / (1 + s * t)) β).1 =
    !![(β : ℂ)⁻¹, (β - (β : ℂ)⁻¹) * (s * (1 + t) / (1 + s * t)); 0, β] := fun _ => rfl
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hA,
    Matrix.adjugate_fin_two_of, coe_parabolicMatrix_one, Matrix.mul_fin_two, Units.val_mul, hμ]
  simp
  field_simp
  ring

/-- The equation of the second band. -/
theorem second_eq_of_moebius {κ : ℂˣ} {n : ℤ} (ht : t ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s - 1 ≠ 0)
    (ht1 : t + 1 ≠ 0) (ht2 : t - 1 ≠ 0)
    (hκ : (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1))) (hp : B 0 0 ^ 2 * t = s)
    (h : moebius (lowerAxis c κ ^ (-n)) = moebius B) :
    s / t = ((s + 1) * (t - 1) / ((s - 1) * (t + 1))) ^ (2 * n) := by
  have h1 : B 0 0 ^ 2 = ((κ ^ (-n) : ℂˣ) : ℂ) ^ 2 := by
    rw [← map_zpow (lowerAxis c)] at h
    have h2 : (lowerAxis c (κ ^ (-n))).1 0 0 = ((κ ^ (-n) : ℂˣ) : ℂ) := rfl
    rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
    · rw [← h2, e]
    · rw [← h2, e, Matrix.neg_apply, neg_sq]
  rw [(div_eq_iff ht).2 hp.symm, h1,
    show (s + 1) * (t - 1) / ((s - 1) * (t + 1)) = -(κ : ℂ)⁻¹ by rw [hκ]; field_simp,
    (even_two_mul n).neg_zpow, inv_zpow', Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- A number off the unit circle is not a square root of one. -/
theorem sq_ne_one_of_norm_ne_one {x : ℂ} (hx : ‖x‖ ≠ 1) : x ^ 2 ≠ 1 := fun h => hx (by
  rcases sq_eq_one_iff.1 h with rfl | rfl <;> simp)

/-- A power of a number off the unit circle lies off the unit circle. -/
theorem norm_zpow_ne_one {x : ℂ} (hx : ‖x‖ ≠ 1) (hx0 : x ≠ 0) {j : ℤ} (hj : j ≠ 0) :
    ‖x ^ j‖ ≠ 1 := fun h => hj (zpow_right_injective₀ (norm_pos_iff.2 hx0) hx (by
  show ‖x‖ ^ j = ‖x‖ ^ (0 : ℤ)
  rw [← norm_zpow, h, zpow_zero]))

/-- The shapes are not degenerate if they satisfy the equation of the first band. -/
theorem factors_ne_zero_of_add_eq_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs1 : s - 1 ≠ 0)
    (hst : 1 + s * t ≠ 0) (h : a * ((s - 1) * (t - 1)) + b * ((s + 1) * (t + 1)) = 0) :
    s + 1 ≠ 0 ∧ t - 1 ≠ 0 ∧ t + 1 ≠ 0 := by
  have ht1 : t - 1 ≠ 0 := fun e => by
    have h1 : b * 2 * (1 + s * t) = 0 := by linear_combination h - (a * (s - 1) - b * (s - 1)) * e
    exact mul_ne_zero (mul_ne_zero hb two_ne_zero) hst h1
  exact ⟨fun e => mul_ne_zero ha (mul_ne_zero hs1 ht1) (by linear_combination h - b * (t + 1) * e),
    ht1, fun e => mul_ne_zero ha (mul_ne_zero hs1 ht1)
      (by linear_combination h - b * (s + 1) * e)⟩

/-- **The equations of the shapes for an even first band.** -/
theorem exists_isShapePair_even {m n : ℤ} (hm : m ≠ 0) (hτ : τ ≠ 0) (hB : B 0 1 = 0)
    (h0 : B 1 0 + B 1 1 ≠ 0) (h1 : B 0 0 ≠ B 1 0 + B 1 1) (hBn : B 0 0 ^ 2 ≠ 1)
    (hV : V = parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹) (hV0 : V 1 0 = 0)
    (hVn : ‖V 1 1‖ ≠ 1)
    (hW : W = V ^ m * (parabolicMatrix 1 τ)⁻¹ * (V ^ m)⁻¹ * parabolicMatrix 1 τ) (hW0 : W 0 1 = 0)
    (hWB : moebius (W ^ (-n)) = moebius B) :
    ∃ (s t : ℂ) (κ μ : ℂˣ), IsShapePair (2 * m) (2 * n) s t ∧ (μ : ℂ) = s * t ∧
      (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) ∧ τ = (s * t - 1) / (s - 1) ∧
      V = upperAxis (s * (1 + t) / (1 + s * t)) μ ∧ W = lowerAxis ((1 - t) / (s - t)) κ := by
  obtain ⟨s, t, hs, ht, hs1, hp, rfl, hB'⟩ := exists_shape_of_commutator hτ hB (hV ▸ hV0) h0 h1
  have hst0 := mul_ne_zero hs ht
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂˣ, (μ : ℂ) = s * t := ⟨.mk0 _ hst0, rfl⟩
  have hV1 := (congrArg Subtype.val hV).trans (coe_commutator_eq hs hs1 ht hp hB')
  rw [hV1] at hVn
  replace hVn : ‖s * t‖ ≠ 1 := hVn
  have hst2 := sq_ne_one_of_norm_ne_one hVn
  have hst : 1 + s * t ≠ 0 := fun h => hst2 (by linear_combination (s * t - 1) * h)
  have hst' : s * t - 1 ≠ 0 := fun h => hst2 (by linear_combination (s * t + 1) * h)
  have hne : s ≠ t := fun e => hBn (mul_right_cancel₀ ht (by rw [hp, e, one_mul]))
  have hV2 := eq_upperAxis ht hs hst hμ hV1
  rw [hV2, ← map_zpow] at hW
  have hα := norm_zpow_ne_one hVn hst0 hm
  rw [← hμ, ← Units.val_zpow_eq_zpow_val] at hα
  rw [hW, second_even_apply hs1 hst, div_eq_zero_iff] at hW0
  obtain ⟨α, hα'⟩ : ∃ α, μ ^ m = α := ⟨_, rfl⟩
  rw [hα'] at hα hW0 hW
  have hα0 : (α : ℂ) ≠ 0 := α.ne_zero
  have e := ((mul_eq_zero.1 (hW0.resolve_right (mul_ne_zero (mul_ne_zero hs1 (pow_ne_zero 2 hα0))
    (pow_ne_zero 2 hst)))).resolve_left
      (mul_ne_zero (mul_ne_zero hs hst') (sub_ne_zero.2 (sq_ne_one_of_norm_ne_one hα))))
  rw [← one_mul ((s - 1) * (t - 1))] at e
  obtain ⟨hs2, ht1, ht2⟩ := factors_ne_zero_of_add_eq_zero one_ne_zero (pow_ne_zero 2 hα0) hs1 hst e
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂˣ, (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) :=
    ⟨.mk0 _ (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs1 ht2)) (mul_ne_zero hs2 ht1)), rfl⟩
  have hα2 : (α : ℂ) ^ 2 = -((s - 1) * (t - 1)) / ((s + 1) * (t + 1)) := by
    rw [eq_div_iff (mul_ne_zero hs2 ht2)]
    linear_combination e
  have h2 := relation_even (μ := α) hs2 hs1 ht2 ht1 hst (sub_ne_zero.2 hne) hκ
    (inv_eq_of_mul_eq_one_right (by
      rw [← mul_assoc, ← sq, hα2]
      field_simp))
  rw [← eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, inv_inv] at h2
  have hW2 : W = lowerAxis ((1 - t) / (s - t)) κ := by rw [hW, h2]
  rw [hW2] at hWB
  refine ⟨s, t, κ, μ, ⟨hs, ht, fun h => mul_ne_zero hs1 hs2 (by linear_combination h),
    fun h => mul_ne_zero ht1 ht2 (by linear_combination h), hst2, hne, ?_,
    second_eq_of_moebius ht hs2 hs1 ht2 ht1 hκ hp hWB⟩, hμ, hκ, rfl, hV2, hW2⟩
  rw [(even_two_mul m).neg_zpow, ← hμ, ← hα2, ← hα', Units.val_zpow_eq_zpow_val, ← zpow_natCast,
    ← zpow_mul, mul_comm]
  rfl

/-- **The equations of the shapes for an odd first band.** -/
theorem exists_isShapePair_odd {r n : ℤ} (hτ : τ ≠ 0) (hB : B 0 1 = 0)
    (h0 : B 1 0 + B 1 1 ≠ 0) (h1 : B 0 0 ≠ B 1 0 + B 1 1) (hBn : B 0 0 ^ 2 ≠ 1)
    (hV : V = parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹) (hV0 : V 1 0 = 0)
    (hVn : ‖V 1 1‖ ≠ 1)
    (hW : W = V ^ r * parabolicMatrix 1 τ * (V ^ (r + 1))⁻¹ * parabolicMatrix 1 τ)
    (hW0 : W 0 1 = 0) (hWB : moebius (W ^ (-n)) = moebius B) :
    ∃ (s t : ℂ) (κ μ : ℂˣ), IsShapePair (2 * r + 1) (2 * n) s t ∧ (μ : ℂ) = s * t ∧
      (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) ∧ τ = (s * t - 1) / (s - 1) ∧
      V = upperAxis (s * (1 + t) / (1 + s * t)) μ ∧ W = lowerAxis ((1 - t) / (s - t)) κ := by
  obtain ⟨s, t, hs, ht, hs1, hp, rfl, hB'⟩ := exists_shape_of_commutator hτ hB (hV ▸ hV0) h0 h1
  have hst0 := mul_ne_zero hs ht
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂˣ, (μ : ℂ) = s * t := ⟨.mk0 _ hst0, rfl⟩
  have hV1 := (congrArg Subtype.val hV).trans (coe_commutator_eq hs hs1 ht hp hB')
  rw [hV1] at hVn
  replace hVn : ‖s * t‖ ≠ 1 := hVn
  have hst2 := sq_ne_one_of_norm_ne_one hVn
  have hst : 1 + s * t ≠ 0 := fun h => hst2 (by linear_combination (s * t - 1) * h)
  have hst' : s * t - 1 ≠ 0 := fun h => hst2 (by linear_combination (s * t + 1) * h)
  have hne : s ≠ t := fun e => hBn (mul_right_cancel₀ ht (by rw [hp, e, one_mul]))
  have hV2 := eq_upperAxis ht hs hst hμ hV1
  rw [hV2, ← map_zpow, ← map_zpow, zpow_add_one] at hW
  have hα := norm_zpow_ne_one hVn hst0 (j := 2 * r + 1) (by omega)
  rw [hW, second_odd_apply hs ht hs1 hst hμ, div_eq_zero_iff] at hW0
  obtain ⟨α, hα'⟩ : ∃ α, μ ^ r = α := ⟨_, rfl⟩
  have hα1 : (s * t) ^ (2 * r + 1) = (α : ℂ) ^ 2 * (s * t) := by
    rw [zpow_add_one₀ hst0, ← hα', Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, hμ,
      mul_comm r]
    rfl
  rw [hα1] at hα
  rw [hα'] at hW0 hW
  have hα0 : (α : ℂ) ≠ 0 := α.ne_zero
  have e := ((mul_eq_zero.1 (hW0.resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1
    (pow_ne_zero 2 hα0)) (pow_ne_zero 2 hst)) ht))).resolve_left
      (mul_ne_zero hst' fun h => hα (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one])))
  rw [← one_mul ((s - 1) * (t - 1)), ← mul_assoc ((α : ℂ) ^ 2), sub_eq_add_neg, ← neg_mul] at e
  obtain ⟨hs2, ht1, ht2⟩ := factors_ne_zero_of_add_eq_zero one_ne_zero
    (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hα0) hst0)) hs1 hst e
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂˣ, (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) :=
    ⟨.mk0 _ (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs1 ht2)) (mul_ne_zero hs2 ht1)), rfl⟩
  have hα2 : (α : ℂ) ^ 2 * (s * t) = (s - 1) * (t - 1) / ((s + 1) * (t + 1)) := by
    rw [eq_div_iff (mul_ne_zero hs2 ht2)]
    linear_combination -e
  have h2 := relation_odd (μ := α) hs ht hs2 hs1 ht2 ht1 hst (sub_ne_zero.2 hne) hμ hκ
    (inv_eq_of_mul_eq_one_right (by
      rw [← mul_assoc, ← sq, mul_div_assoc, ← mul_assoc, hα2]
      field_simp))
  rw [← eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, inv_inv] at h2
  have hW2 : W = lowerAxis ((1 - t) / (s - t)) κ := by rw [hW, h2]
  rw [hW2] at hWB
  refine ⟨s, t, κ, μ, ⟨hs, ht, fun h => mul_ne_zero hs1 hs2 (by linear_combination h),
    fun h => mul_ne_zero ht1 ht2 (by linear_combination h), hst2, hne, ?_,
    second_eq_of_moebius ht hs2 hs1 ht2 ht1 hκ hp hWB⟩, hμ, hκ, rfl, hV2, hW2⟩
  rw [(odd_two_mul_add_one r).neg_zpow, hα1, hα2, neg_div]

end KashaevVolumeConjecture.DoubleTwist
