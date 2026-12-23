/-
Tests for the Cayley transform of complex structures.
-/
import Canon.Published2.CayleyTransform
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the Cayley transform of complex structures

The transform and its inverse are inverse bijections; the tame complex structures are those whose
transform decreases norms; an example in the plane; the structure `-i`, which has no transform.
-/

noncomputable section

namespace Published2.CayleyTransform.Sanity

section Ring

variable {A : Type*} [Ring A] {i J μ : A}

/-- The structure `i` itself has coordinate zero. -/
theorem cayley_self (i : A) : cayley i i = 0 := by
  rw [cayley, sub_self, mul_zero]

/-- The coordinate zero is that of `i`. -/
theorem inverseCayley_zero (i : A) : inverseCayley i 0 = i := by
  rw [inverseCayley, add_zero, one_mul, Ring.inverse_one, mul_one]

private theorem add_mul_cayley (h : IsUnit (J + i)) : (J + i) * cayley i J = i - J := by
  rw [cayley, ← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]

/-- The transform of a complex structure anticommutes with `i`. -/
theorem cayley_mul (hi : i * i = -1) (hJ : J * J = -1) (h : IsUnit (J + i)) :
    cayley i J * i = -(i * cayley i J) := by
  refine h.mul_left_cancel ?_
  have h1 : (J + i) * i = J * (J + i) := by rw [add_mul, mul_add, hi, hJ, add_comm]
  have h2 : (i - J) * i = -(J * (i - J)) := by
    rw [sub_mul, mul_sub, hi, hJ]
    abel
  rw [← mul_assoc, add_mul_cayley h, mul_neg, ← mul_assoc, h1, mul_assoc, add_mul_cayley h, h2]

private theorem add_mul_one_add_cayley (h : IsUnit (J + i)) :
    (J + i) * (1 + cayley i J) = 2 * i := by
  rw [mul_add, mul_one, add_mul_cayley h, two_mul]
  abel

private theorem isUnit_of_mul_self (hi : i * i = -1) : IsUnit i :=
  ⟨⟨i, -i, by rw [mul_neg, hi, neg_neg], by rw [neg_mul, hi, neg_neg]⟩, rfl⟩

private theorem isUnit_one_add_cayley (hi : i * i = -1) (h2 : IsUnit (2 : A))
    (h : IsUnit (J + i)) : IsUnit (1 + cayley i J) := by
  have hu := h2.mul (isUnit_of_mul_self hi)
  obtain ⟨u, hJu⟩ := h
  rwa [← add_mul_one_add_cayley ⟨u, hJu⟩, ← hJu, Units.isUnit_units_mul] at hu

private theorem inverseCayley_mul (h : IsUnit (1 + μ)) :
    inverseCayley i μ * (1 + μ) = (1 + μ) * i := by
  rw [inverseCayley, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

/-- The inverse transform of an endomorphism that anticommutes with `i` is a complex structure. -/
theorem inverseCayley_mul_self (hi : i * i = -1) (h : IsUnit (1 + μ)) :
    inverseCayley i μ * inverseCayley i μ = -1 := by
  refine h.mul_right_cancel ?_
  rw [mul_assoc, inverseCayley_mul h, ← mul_assoc, inverseCayley_mul h, mul_assoc, hi]
  simp

private theorem inverseCayley_add (hμ : μ * i = -(i * μ)) (h : IsUnit (1 + μ)) :
    (inverseCayley i μ + i) * (1 + μ) = 2 * i := by
  rw [add_mul, inverseCayley_mul h, add_mul, mul_add, hμ, two_mul, one_mul, mul_one]
  abel

/-- **The complex structures near `i`.** The Cayley transform is a bijection from the complex
structures `J` with `J + i` invertible to the endomorphisms `μ` that anticommute with `i` and for
which `1 + μ` is invertible. The inverse transform is its inverse. -/
theorem bijOn_cayley (hi : i * i = -1) (h2 : IsUnit (2 : A)) :
    Set.BijOn (cayley i) {J | J * J = -1 ∧ IsUnit (J + i)}
        {μ | μ * i = -(i * μ) ∧ IsUnit (1 + μ)} ∧
      Set.InvOn (inverseCayley i) (cayley i) {J | J * J = -1 ∧ IsUnit (J + i)}
        {μ | μ * i = -(i * μ) ∧ IsUnit (1 + μ)} := by
  have hu : IsUnit (2 * i) := h2.mul (isUnit_of_mul_self hi)
  have h1 : Set.MapsTo (cayley i) {J | J * J = -1 ∧ IsUnit (J + i)}
      {μ | μ * i = -(i * μ) ∧ IsUnit (1 + μ)} := fun J hJ =>
    ⟨cayley_mul hi hJ.1 hJ.2, isUnit_one_add_cayley hi h2 hJ.2⟩
  have h3 : Set.MapsTo (inverseCayley i) {μ | μ * i = -(i * μ) ∧ IsUnit (1 + μ)}
      {J | J * J = -1 ∧ IsUnit (J + i)} := fun μ hμ => by
    refine ⟨inverseCayley_mul_self hi hμ.2, ?_⟩
    obtain ⟨u, hμu⟩ := hμ.2
    rwa [← inverseCayley_add hμ.1 hμ.2, ← hμu, Units.isUnit_mul_units] at hu
  have h4 : Set.InvOn (inverseCayley i) (cayley i) {J | J * J = -1 ∧ IsUnit (J + i)}
      {μ | μ * i = -(i * μ) ∧ IsUnit (1 + μ)} := by
    refine ⟨fun J hJ => ?_, fun μ hμ => ?_⟩
    · refine (h1 hJ).2.mul_right_cancel ?_
      have h4 : (J + i) * J = i * (J + i) := by rw [add_mul, mul_add, hi, hJ.1, add_comm]
      refine hJ.2.mul_left_cancel ?_
      rw [inverseCayley_mul (h1 hJ).2, ← mul_assoc, ← mul_assoc, add_mul_one_add_cayley hJ.2, h4,
        mul_assoc i, add_mul_one_add_cayley hJ.2, two_mul, mul_add, add_mul]
    · refine (h3 hμ).2.mul_left_cancel ?_
      have h4 := inverseCayley_add hμ.1 hμ.2
      rw [mul_add, mul_one, two_mul, ← eq_sub_iff_add_eq'] at h4
      rw [add_mul_cayley (h3 hμ).2, h4]
      abel
  exact ⟨h4.bijOn h1 h3, h4⟩

end Ring

section Tame

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem inner_eq {J : V →L[ℝ] V} (h : IsUnit (J + Complex.I • ContinuousLinearMap.id ℝ V))
    {w z : V} (hz : cayley (Complex.I • ContinuousLinearMap.id ℝ V) J w = z) :
    (⟪Complex.I • (w + z), J (w + z)⟫_ℂ).re = ‖w‖ ^ 2 - ‖z‖ ^ 2 := by
  have h1 : J z + Complex.I • z = Complex.I • w - J w :=
    hz ▸ DFunLike.congr_fun (add_mul_cayley h) w
  have h2 : J (w + z) = Complex.I • (w - z) := by
    rw [map_add, smul_sub, eq_sub_of_add_eq h1]
    abel
  rw [h2, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, inner_add_left, inner_sub_right, inner_sub_right]
  have h3 : (⟪z, w⟫_ℂ).re = (⟪w, z⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have h4 : ∀ v : V, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Complex.add_re, Complex.sub_re, Complex.sub_re, h3, h4, h4]
  ring

/-- **Tame complex structures.** Let `J + i` be invertible. The standard symplectic form
`ω(v, w) = Re ⟪i v, w⟫` is positive on all pairs `(v, J v)` with `v ≠ 0` exactly when the Cayley
transform of `J` decreases the norm of every vector but zero. -/
theorem forall_inner_pos_iff {J : V →L[ℝ] V}
    (h : IsUnit (J + Complex.I • ContinuousLinearMap.id ℝ V)) :
    (∀ v ≠ 0, 0 < (⟪Complex.I • v, J v⟫_ℂ).re) ↔
      ∀ w ≠ 0, ‖cayley (Complex.I • ContinuousLinearMap.id ℝ V) J w‖ < ‖w‖ := by
  have hlt : ∀ w, 0 < ‖w‖ ^ 2 - ‖cayley (Complex.I • ContinuousLinearMap.id ℝ V) J w‖ ^ 2 ↔
      ‖cayley (Complex.I • ContinuousLinearMap.id ℝ V) J w‖ < ‖w‖ := fun w => by
    rw [sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hi : (Complex.I • ContinuousLinearMap.id ℝ V) * (Complex.I • ContinuousLinearMap.id ℝ V) =
      (-1 : V →L[ℝ] V) := by
    ext v
    simp [smul_smul]
  have h2 : IsUnit (2 : V →L[ℝ] V) := by
    have := (IsUnit.mk0 (2 : ℝ) two_ne_zero).map (algebraMap ℝ (V →L[ℝ] V))
    rwa [map_ofNat] at this
  obtain ⟨u, hu⟩ := isUnit_one_add_cayley hi h2 h
  constructor
  · intro hJ w hw
    rw [← hlt, ← inner_eq h rfl]
    refine hJ _ fun h0 => hw ?_
    have h3 : (u : V →L[ℝ] V) w = 0 := by
      rw [hu]
      exact h0
    have h4 := DFunLike.congr_fun u.inv_mul w
    rw [mul_apply_eq_comp, h3, map_zero] at h4
    exact h4.symm
  · intro hJ v hv
    have h3 := DFunLike.congr_fun u.mul_inv v
    rw [mul_apply_eq_comp, hu] at h3
    have h4 := inner_eq (w := (↑u⁻¹ : V →L[ℝ] V) v) h rfl
    have h5 : (↑u⁻¹ : V →L[ℝ] V) v ≠ 0 := fun h0 => hv (by
      rw [h0, map_zero] at h3
      exact h3.symm)
    have h6 := (hlt _).2 (hJ _ h5)
    rw [← h4] at h6
    have h7 : (↑u⁻¹ : V →L[ℝ] V) v +
        cayley (Complex.I • ContinuousLinearMap.id ℝ V) J ((↑u⁻¹ : V →L[ℝ] V) v) = v := h3
    rwa [h7] at h6

/-- In finite dimension a complex structure is tame only if its sum with `i` is invertible, so that
all tame complex structures have a Cayley transform. -/
theorem isUnit_of_forall_inner_pos [FiniteDimensional ℂ V] {J : V →L[ℝ] V}
    (h : ∀ v ≠ 0, 0 < (⟪Complex.I • v, J v⟫_ℂ).re) :
    IsUnit (J + Complex.I • ContinuousLinearMap.id ℝ V) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have := FiniteDimensional.complete ℂ V
  have hinj : Function.Injective (J + Complex.I • ContinuousLinearMap.id ℝ V) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h0 => ?_
    have h1 : J v = -(Complex.I • v) := eq_neg_of_add_eq_zero_left hv
    have h2 := h v h0
    rw [h1, inner_neg_right, Complex.neg_re, inner_self_eq_norm_sq_to_K] at h2
    norm_cast at h2
    exact absurd h2 (not_lt.2 (neg_nonpos.2 (sq_nonneg _)))
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (J + Complex.I • ContinuousLinearMap.id ℝ V).toLinearMap)).1 hinj⟩

end Tame

section Plane

/-- The complex structure of the plane that sends `1` to `r i` and `i` to `-1 / r`. -/
def stretched (r : ℝ) : ℂ →L[ℝ] ℂ :=
  (r : ℂ) • Complex.I • Complex.ofRealCLM ∘L Complex.reCLM -
    (r⁻¹ : ℂ) • Complex.ofRealCLM ∘L Complex.imCLM

private theorem stretched_apply (r : ℝ) (v : ℂ) : stretched r v = ⟨-(r⁻¹ * v.im), r * v.re⟩ := by
  apply Complex.ext <;> simp [stretched]

/-- **Example.** The Cayley transform of the complex structure that sends `1` to `r i` is the
complex conjugation times `(1 - r) / (1 + r)`. -/
theorem cayley_stretched {r : ℝ} (h0 : r ≠ 0) (h1 : r ≠ -1) :
    stretched r * stretched r = -1 ∧
      cayley (Complex.I • ContinuousLinearMap.id ℝ ℂ) (stretched r) =
        ((1 - r) / (1 + r)) • Complex.conjCLE.toContinuousLinearMap := by
  have h2 : 1 + r ≠ 0 := fun h => h1 (by linarith)
  have h3 : IsUnit (stretched r + Complex.I • ContinuousLinearMap.id ℝ ℂ) := by
    have h4 : (stretched r + Complex.I • ContinuousLinearMap.id ℝ ℂ) *
        (stretched r + Complex.I • ContinuousLinearMap.id ℝ ℂ) =
        algebraMap ℝ _ (-((1 + r) * (1 + r⁻¹))) := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [mul_apply_eq_comp]
      apply Complex.ext
      · simp [stretched_apply]
        ring
      · simp [stretched_apply]
        ring
    have h5 : 1 + r⁻¹ ≠ 0 := fun h => h2 (by linear_combination r * h - mul_inv_cancel₀ h0)
    rw [← isUnit_pow_iff two_ne_zero, sq, h4]
    exact (neg_ne_zero.2 (mul_ne_zero h2 h5)).isUnit.map _
  refine ⟨?_, h3.mul_left_cancel ?_⟩
  · ext v
    rw [mul_apply_eq_comp, stretched_apply, stretched_apply]
    apply Complex.ext <;> simp [h0]
  · obtain ⟨c, hc⟩ : ∃ c, c = (1 - r) / (1 + r) := ⟨_, rfl⟩
    rw [eq_div_iff h2] at hc
    rw [add_mul_cayley h3, ← eq_div_iff h2 |>.2 hc]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mul_apply_eq_comp]
    apply Complex.ext
    · simp [stretched_apply]
      linear_combination (-v.im * r⁻¹) * hc + v.im * (c + 1) * mul_inv_cancel₀ h0
    · simp [stretched_apply]
      linear_combination (-v.re) * hc

/-- The structure `-i` has no coordinate: its transform is the default value zero. -/
theorem cayley_neg {A : Type*} [Ring A] (i : A) : cayley i (-i) = 0 := by
  rw [cayley, neg_add_cancel, Ring.inverse_zero, zero_mul]

end Plane

end Published2.CayleyTransform.Sanity

end
