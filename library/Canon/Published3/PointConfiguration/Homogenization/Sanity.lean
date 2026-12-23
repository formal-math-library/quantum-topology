/-
Tests for homogenisations of point configurations.
-/
import Canon.Published3.PointConfiguration.Homogenization
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Homogenisations: tests

* `isHomogenization_standard`, `isHomogenization_smul`: the vectors `(p j, 1)` and their positive
  multiples.
* `exists_pos`, `isHomogenization_of_pos`: a homogenisation lies in an open half-space, and all
  vectors of an open half-space are a homogenisation of the points on their rays.
* `linearIndependent_iff`: the vectors are linearly independent exactly when the points are affinely
  independent.
* `eq_iff`: two vectors have the same ray exactly when their points are equal.
* `not_isHomogenization_neg`: opposite vectors are no homogenisation.
-/

namespace Published3.PointConfiguration

namespace HomogenizationSanity

variable {J E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W] {p : J → E}
  {w : J → W}

/-- **The usual homogenisation** puts the points in the affine hyperplane at height one. -/
theorem isHomogenization_standard (p : J → E) : IsHomogenization p fun j => (p j, (1 : ℝ)) :=
  ⟨LinearMap.id, Function.injective_id, fun j => ⟨1, one_pos, by simp⟩⟩

/-- The vectors may be replaced by positive multiples. -/
theorem isHomogenization_smul (h : IsHomogenization p w) {c : J → ℝ} (hc : ∀ j, 0 < c j) :
    IsHomogenization p fun j => c j • w j := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, fun j => ?_⟩
  obtain ⟨d, hd, hj⟩ := h j
  exact ⟨c j * d, mul_pos (hc j) hd, by rw [map_smul, hj, mul_smul]⟩

/-- **The half-space**: some linear function is positive at all vectors of a homogenisation. -/
theorem exists_pos (h : IsHomogenization p w) : ∃ τ : W →ₗ[ℝ] ℝ, ∀ j, 0 < τ (w j) := by
  obtain ⟨L, -, h⟩ := h
  refine ⟨(LinearMap.snd ℝ E ℝ).comp L, fun j => ?_⟩
  obtain ⟨c, hc, hj⟩ := h j
  rw [LinearMap.comp_apply, hj]
  simpa using hc

/-- **Vectors of a half-space**: when a linear function `τ` is positive at all vectors, they are a
homogenisation of the points where their rays meet the affine hyperplane on which `τ` is one. -/
theorem isHomogenization_of_pos {τ : W →ₗ[ℝ] ℝ} (h : ∀ j, 0 < τ (w j)) :
    IsHomogenization (fun j => (τ (w j))⁻¹ • w j) w :=
  ⟨LinearMap.id.prod τ, fun a b hab => congrArg Prod.fst hab, fun j => ⟨τ (w j), h j, by
    ext
    · simp [smul_smul, mul_inv_cancel₀ (h j).ne']
    · simp⟩⟩

/-- **Independence**: the vectors are linearly independent exactly when the points are affinely
independent. -/
theorem linearIndependent_iff (h : IsHomogenization p w) :
    LinearIndependent ℝ w ↔ AffineIndependent ℝ p := by
  obtain ⟨L, hL, h⟩ := h
  choose c hc h using h
  rw [affineIndependent_iff, linearIndependent_iff']
  have key (t : Finset J) (a : J → ℝ) : ∑ j ∈ t, a j • w j = 0 ↔
      ∑ j ∈ t, a j * c j = 0 ∧ ∑ j ∈ t, (a j * c j) • p j = 0 := by
    rw [← map_eq_zero_iff L hL, map_sum]
    simp only [map_smul, h, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_smul, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero]
    exact and_comm
  constructor
  · intro hw t a h1 h2 j hj
    have h3 := hw t (fun i => a i / c i) ((key t _).mpr (by
      simp only [div_mul_cancel₀ _ (hc _).ne']
      exact ⟨h1, h2⟩)) j hj
    exact (div_eq_zero_iff.mp h3).resolve_right (hc j).ne'
  · intro hp t a h1 j hj
    obtain ⟨h2, h3⟩ := (key t a).mp h1
    exact (mul_eq_zero.mp (hp t (fun i => a i * c i) h2 h3 j hj)).resolve_right (hc j).ne'

/-- **Rays**: two points are equal exactly when their vectors are positive multiples of each
other. -/
theorem eq_iff (h : IsHomogenization p w) (i j : J) :
    p i = p j ↔ ∃ c : ℝ, 0 < c ∧ w i = c • w j := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨a, ha, hi⟩ := h i
  obtain ⟨b, hb, hj⟩ := h j
  constructor
  · intro hij
    refine ⟨a / b, div_pos ha hb, hL ?_⟩
    rw [map_smul, hi, hj, smul_smul, div_mul_cancel₀ _ hb.ne', hij]
  · rintro ⟨c, hc, hij⟩
    rw [hij, map_smul, hj, smul_smul] at hi
    have h1 : c * b = a := by simpa using congrArg Prod.snd hi
    have h2 : (c * b) • p j = a • p i := congrArg Prod.fst hi
    rw [h1] at h2
    exact (smul_right_injective E ha.ne' h2).symm

/-- Two opposite vectors are not a homogenisation of any two points. -/
theorem not_isHomogenization_neg (p : Fin 2 → E) (x : W) : ¬ IsHomogenization p ![x, -x] := by
  intro h
  obtain ⟨τ, hτ⟩ := exists_pos h
  have h0 := hτ 0
  have h1 := hτ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg] at h0 h1
  exact (neg_pos.mp h1).not_gt h0

end HomogenizationSanity

end Published3.PointConfiguration
