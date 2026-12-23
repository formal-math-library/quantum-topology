/-
Tests for the topological vertex in the crystal variable.
-/
import Canon.SymmetricFunction.TopologicalVertex.Crystal
import Canon.SymmetricFunction.TopologicalVertex.Sanity

/-!
# Tests for the vertex in the crystal variable

Below `x = q^(1/2)`.

* the substitution sends `x` to `x⁻¹` and is an involution, and carries the crystal vertex to the
  series of the vertex in `t = x`;
* power sums at `q^(-ρ)` and at `q^(-(1)-ρ)` in the form of `|q| < 1`;
* cyclic symmetry, values with one box and two boxes, and one that tells the legs apart;
* with the prefactor of the other sign the function is not cyclic.
-/

noncomputable section

namespace TopologicalVertex.CrystalSanity

open SymmetricFunction YoungDiagram TopologicalVertex.Sanity

/-- The substitution sends `q^(1/2)` to its inverse. -/
theorem invertVariable_X : invertVariable RatFunc.X = RatFunc.X⁻¹ := by
  have h : invertVariable (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) =
      RatFunc.X⁻¹ := by
    rw [invertVariable, RatFunc.liftRingHom_apply]
    simp
  rwa [RatFunc.algebraMap_X] at h

/-- The substitution is an involution. -/
theorem invertVariable_invertVariable (f : RatFunc ℚ) : invertVariable (invertVariable f) = f := by
  have h : ∀ p : Polynomial ℚ,
      invertVariable (invertVariable (algebraMap _ (RatFunc ℚ) p)) = algebraMap _ _ p := fun p => by
    have : ((invertVariable.comp invertVariable).comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) :=
      Polynomial.ringHom_ext (fun r => by simp)
        (by simp [invertVariable_X])
    exact RingHom.congr_fun this p
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, h, h]

/-- In `t = x` the crystal vertex is the series of the vertex. -/
theorem expansion_crystalVertex (lam μ ν : YoungDiagram) :
    expansion (invertVariable (crystalVertex lam μ ν)) = vertexSeries lam μ ν := by
  rw [crystalVertex, invertVariable_invertVariable, expansion_vertex]

/-- At `q^(-ρ)` the power sum of degree `k` is `x^k / (1 - x^(2k))`. -/
theorem invertVariable_powerSum_bot (k : ℕ) :
    invertVariable (shiftedEval ⊥ (powerSum ℚ (k + 1))) =
      RatFunc.X ^ (k + 1) / (1 - RatFunc.X ^ (2 * (k + 1))) := by
  rw [shiftedEval_powerSum_bot]
  simp only [map_div₀, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
  have hX : (RatFunc.X : RatFunc ℚ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hX' : (RatFunc.X : RatFunc ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [pow_mul', inv_eq_one_div, inv_eq_one_div]
  field_simp

/-- One box replaces the first term `x` of `q^(-ρ)` by `x⁻¹`. -/
theorem invertVariable_powerSum_box (k : ℕ) :
    invertVariable (shiftedEval (ofRowLens [1] (by decide)) (powerSum ℚ (k + 1))) =
      invertVariable (shiftedEval ⊥ (powerSum ℚ (k + 1))) + (RatFunc.X ^ (k + 1))⁻¹ -
        RatFunc.X ^ (k + 1) := by
  rw [shiftedEval_powerSum_box]
  simp only [map_sub, map_add, map_inv₀, map_pow, invertVariable_X, inv_pow, inv_inv]

/-- The crystal vertex is invariant under a rotation of its legs. -/
theorem crystalVertex_cyclic (lam μ ν : YoungDiagram) :
    crystalVertex lam μ ν = crystalVertex μ ν lam :=
  congrArg invertVariable (vertex_cyclic lam μ ν).1

/-- The vertex with empty legs is `1`. -/
theorem crystalVertex_bot : crystalVertex ⊥ ⊥ ⊥ = 1 := by
  rw [crystalVertex, vertex_bot, map_one]

/-- A box on any leg gives `q^(1/2)/(1 - q)`. -/
theorem crystalVertex_box :
    crystalVertex (ofRowLens [1] (by decide)) ⊥ ⊥ = RatFunc.X / (1 - RatFunc.X ^ 2) ∧
      crystalVertex ⊥ (ofRowLens [1] (by decide)) ⊥ = RatFunc.X / (1 - RatFunc.X ^ 2) ∧
      crystalVertex ⊥ ⊥ (ofRowLens [1] (by decide)) = RatFunc.X / (1 - RatFunc.X ^ 2) := by
  have h : invertVariable (unknotW (ofRowLens [1] (by decide))) =
      RatFunc.X / (1 - RatFunc.X ^ 2) := by
    rw [unknotW_box]
    simp only [map_div₀, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    have := RatFunc.X_ne_zero (K := ℚ)
    field_simp
  exact ⟨by rw [crystalVertex, (vertex_one_leg _).1, h],
    by rw [crystalVertex, (vertex_one_leg _).2.1, h],
    by rw [crystalVertex, (vertex_one_leg _).2.2, h]⟩

/-- A row of two boxes gives `q/((1 - q)(1 - q²))`, a column `q²` over the same. -/
theorem crystalVertex_two_boxes :
    crystalVertex ⊥ (ofRowLens [2] (by decide)) ⊥ =
        RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ∧
      crystalVertex (ofRowLens [2] (by decide)) ⊥ ⊥ =
        RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ∧
      crystalVertex ⊥ ⊥ (ofRowLens [1, 1] (by decide)) =
        RatFunc.X ^ 4 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) := by
  have hX := RatFunc.X_ne_zero (K := ℚ)
  refine ⟨?_, ?_, ?_⟩
  · rw [crystalVertex, (vertex_one_leg _).2.1, unknotW_two_boxes.1]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    field_simp
  · rw [crystalVertex, (vertex_one_leg _).1, unknotW_two_boxes.1]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    field_simp
  · rw [crystalVertex, (vertex_one_leg _).2.2, unknotW_two_boxes.2]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    field_simp

/-- A box on each of the first two legs gives `q/(1 - q)² + 1`. -/
theorem crystalVertex_box_box :
    crystalVertex (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) ⊥ =
      (RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 2 + 1 := by
  rw [crystalVertex, vertex_box_box, map_add, map_mul, map_one, ← pow_two,
    ← crystalVertex_box.1, crystalVertex, (vertex_one_leg _).1]

/-- A box on the middle leg and a row of two on the last; the legs are not interchangeable. -/
theorem crystalVertex_box_row :
    crystalVertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
      RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) *
        (RatFunc.X / (1 - RatFunc.X ^ 2) + RatFunc.X⁻¹ - RatFunc.X ^ 3) := by
  have hX := RatFunc.X_ne_zero (K := ℚ)
  rw [crystalVertex, vertex_box_row_value]
  simp only [map_mul, map_add, map_sub, map_div₀, map_inv₀, map_one, map_pow, invertVariable_X,
    inv_pow, inv_inv]
  field_simp

/-- With the prefactor `q^(+(κ_λ+κ_ν)/2)` at the points `q^(-ν-ρ)` the function is not cyclic. -/
theorem not_cyclic_other_prefactor :
    ¬∀ lam μ ν : YoungDiagram,
      RatFunc.X ^ (2 * (lam.kappa + ν.kappa)) * crystalVertex lam μ ν =
        RatFunc.X ^ (2 * (μ.kappa + lam.kappa)) * crystalVertex μ ν lam := by
  intro h
  have hk : (ofRowLens [2] (by decide)).kappa = 2 := by
    rw [KappaSanity.kappa_eq_two_mul_contentSum]
    decide
  have h' := h ⊥ (ofRowLens [2] (by decide)) ⊥
  rw [crystalVertex_cyclic ⊥ (ofRowLens [2] (by decide)) ⊥, hk, KappaSanity.kappa_values.1,
    crystalVertex_two_boxes.2.1] at h'
  have hX := RatFunc.X_ne_zero (K := ℚ)
  have h2 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos
  have h4 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
  have hv : (RatFunc.X : RatFunc ℚ) ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hX) (mul_ne_zero (sub_ne_zero.2 (sub_ne_zero.1 h2).symm)
      (sub_ne_zero.2 (sub_ne_zero.1 h4).symm))
  have h'' := mul_right_cancel₀ hv h'
  norm_num at h''
  exact h4 (by rw [sub_eq_zero]; exact h''.symm)

end TopologicalVertex.CrystalSanity

end
