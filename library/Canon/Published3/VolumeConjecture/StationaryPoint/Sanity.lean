/-
Tests of the stationary points of the sums at a root of unity.
-/
import Canon.Published3.VolumeConjecture.StationaryPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Stationary points: tests

For the sums of the knots `4₁`, `5₂` and `6₁` the stationary points are the solutions of the
equations which Kashaev solves to find the volumes of the knot complements.

## Main results

* `Published3.RootSum.isStationary_figureEight`, `Published3.RootSum.isStationary_fiveTwo`,
  `Published3.RootSum.isStationary_sixOne`: Kashaev's equations.
-/

namespace Published3.RootSum

open Matrix

variable {K : Type*} [Field K]

/-- The stationary points of the sum of the figure-eight knot are the primitive sixth roots of
unity, the shapes of the regular ideal tetrahedra. -/
theorem isStationary_figureEight (z : K) :
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).IsStationary ![z] ↔
      z ^ 2 - z + 1 = 0 := by
  simp [IsStationary]
  constructor
  · rintro ⟨h0, h⟩
    field_simp at h
    linear_combination -h
  · intro h
    have h0 : z ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨h0, ?_⟩
    field_simp
    linear_combination -h

/-- The stationary points of the sum of the knot `5₂` are the solutions of `u + z = u z`,
`u = (1 - z) ^ 2`. -/
theorem isStationary_fiveTwo (u z : K) :
    (⟨![![0, 1], ![1, 0], ![-1, 1]], ![1, -1, 1], ![2, -1, 0], !![0, -1; 0, 0], ![-1, 0], 0⟩ :
      RootSum (Fin 2) (Fin 3)).IsStationary ![u, z] ↔ u + z = u * z ∧ u = (1 - z) ^ 2 := by
  simp [IsStationary, Fin.forall_fin_succ, Fin.prod_univ_succ]
  constructor
  · rintro ⟨⟨hu, hz⟩, h1, h2⟩
    have hu1 : u - 1 ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at h1
      simp at h1
    have h3 : 1 - u⁻¹ = (u - 1) / u := by field_simp
    rw [h3] at h1
    field_simp at h1 h2
    exact ⟨by linear_combination h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := by
      rintro rfl
      simp_all
    have hu : u ≠ 0 := fun h => by
      rw [h] at h1
      simp [hz] at h1
    have hu1 : u - 1 ≠ 0 := fun h => by
      have : u = 1 := sub_eq_zero.1 h
      subst this
      simp at h1
    have h3 : 1 - u⁻¹ = (u - 1) / u := by field_simp
    refine ⟨⟨hu, hz⟩, ?_, ?_⟩
    · rw [h3]
      field_simp
      linear_combination h1
    · rw [← h2, inv_mul_cancel₀ hu]

/-- The stationary points of Kashaev's sum for the knot `6₁` over the indices `k`, `l`, `m` with
`k + l ≤ m` are the solutions without zeros of `z (1 - z) ^ 2 = -u ^ 2 v`,
`z ^ 2 (1 - u) = u ^ 2 v`, `z (1 - v) = -u v`. -/
theorem isStationary_sixOne (u v z : K) :
    (⟨![![0, 0, 1], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]], ![1, -1, 1, -1, 1],
      ![1, 1, -1, -1, 0], !![1, 1, -2; 0, 0, -1; 0, 0, 1], ![-1, -1, 1], 0⟩ :
      RootSum (Fin 3) (Fin 5)).IsStationary ![u, v, z] ↔
      (u ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0) ∧ z * (1 - z) ^ 2 = -u ^ 2 * v ∧ z ^ 2 * (1 - u) = u ^ 2 * v ∧
        z * (1 - v) = -u * v := by
  have hv : ∀ {x : K}, x ≠ 0 → 1 - x⁻¹ = (x - 1) / x := fun hx => by field_simp
  simp only [IsStationary, Fin.forall_fin_succ, Fin.prod_univ_succ]
  simp
  intro hu hv0 hz
  rw [hv hv0, hv hz]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu1 : 1 - u ≠ 0 := fun h => by simp [h] at h1
    have hv1 : v - 1 ≠ 0 := fun h => by simp [h] at h2
    field_simp at h1 h2 h3
    exact ⟨by linear_combination -h3, by linear_combination -h1, by linear_combination h2⟩
  · rintro ⟨h1, h2, h3⟩
    have huv : u ^ 2 * v ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu) hv0
    have hu1 : 1 - u ≠ 0 := fun h => huv (by rw [← h2, h, mul_zero])
    have hv1 : v - 1 ≠ 0 := fun h => mul_ne_zero hu hv0 (by linear_combination h3 + z * h)
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · linear_combination -h2
    · linear_combination h3
    · linear_combination -h1

/-- At a stationary point no factor vanishes: `z ^ κ j ≠ 1` if the factor `j` has a nonzero
exponent and its linear form is not zero. -/
theorem IsStationary.prod_ne_one {ι J : Type*} [Fintype ι] [Fintype J] {D : RootSum ι J} {z : ι → K}
    (h : D.IsStationary z) {j : J} (hj : D.exponent j ≠ 0) {i : ι} (hi : D.form j i ≠ 0) :
    ∏ k, z k ^ D.form j k ≠ 1 := by
  intro H
  have h1 : ∏ k, z k ^ (D.sign j * D.form j k) = 1 := by
    rcases Int.units_eq_one_or (D.sign j) with hs | hs
    · simpa [hs] using H
    · simpa [hs, Finset.prod_inv_distrib] using H
  have h2 := h.2 i
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [h1, sub_self, zero_zpow _ (mul_ne_zero hj hi)]), mul_zero] at h2
  exact zero_ne_one h2

/-- The number `3` of the field with `7` elements, a primitive sixth root of unity, is a stationary
point of the sum of the figure-eight knot. -/
theorem isStationary_figureEight_three : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).IsStationary
      ![(3 : ZMod 7)] := by
  unfold IsStationary
  decide +kernel

/-- The solution `u = 4`, `z = 6` of Kashaev's equations in the field with `7` elements is a
stationary point of the sum of the knot `5₂`. -/
theorem isStationary_fiveTwo_four_six : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    (⟨![![0, 1], ![1, 0], ![-1, 1]], ![1, -1, 1], ![2, -1, 0], !![0, -1; 0, 0], ![-1, 0], 0⟩ :
      RootSum (Fin 2) (Fin 3)).IsStationary ![(4 : ZMod 7), 6] := by
  unfold IsStationary
  decide +kernel

/-- Zero is no stationary point of the sum of the figure-eight knot. -/
theorem not_isStationary_zero :
    ¬ (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).IsStationary
      ![(0 : ℚ)] :=
  fun h => h.1 0 rfl

end Published3.RootSum
