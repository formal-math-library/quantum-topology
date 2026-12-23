import Canon.Lemmas.Links2.LieSuper.CrossVogel
import Canon.Published2.LieSuper.VogelParameters

/-!
# Tests for the Vogel parameters

* `hasVogelParameters_ospOneTwo_iff`: the Lie superalgebra `osp(1|2)` has the parameters `-2`, `5/2`
  and `1` for the form with `B(h, h) = 2`, and no others.
* `hasVogelParameters_crossSuper_iff`: for the Lie algebra `sl(2)`, as `ℚ³` with the cross product and
  the dot product, the parameters are all triples with the sum `-1` in which `1` occurs; so they are
  not unique.
* `hasVogelParameters_lineSuper_iff`: for the abelian Lie algebra `ℚ` only the sum is determined.
* `eigenvalue_of_supersymmetric`: the eigenvalues of the split Casimir operator on the supersymmetric
  tensors, except the trivial representation, are the parameters with the opposite sign.
* `hasVogelParameters_perm`, `hasVogelParameters_smul`: the order does not matter, and a multiple of
  the form has other multiples as parameters.
-/

namespace Published2.LieSuper.VogelParametersSanity

open scoped TensorProduct
open Polynomial LieSuperalgebraB.Witness

section General

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {hB : g.IsMetrized B} {α β γ : K}

/-- The order of the parameters does not matter. -/
theorem hasVogelParameters_perm (h : HasVogelParameters hB α β γ) :
    HasVogelParameters hB β α γ ∧ HasVogelParameters hB α γ β := by
  refine ⟨⟨fun x y => ?_, fun i j x hx y hy => ?_⟩, ⟨fun x y => ?_, fun i j x hx y hy => ?_⟩⟩
  · rw [h.killing]; ring
  · rw [mul_comm (X + C β), mul_comm β]; exact h.symmetric i j x hx y hy
  · rw [h.killing]; ring
  · rw [mul_right_comm (X + C α), mul_right_comm α]; exact h.symmetric i j x hx y hy

/-- The characteristic identity on all supersymmetric tensors. -/
theorem aeval_of_mem_span {P : K[X]} {κ : K} (h : HasCharacteristicIdentity hB P κ) {t : L ⊗[K] L}
    (ht : t ∈ Submodule.span K {s | ∃ i j : ZMod 2, ∃ x ∈ g.part i, ∃ y ∈ g.part j,
      s = x ⊗ₜ[K] y + (-1 : K) ^ (i.val * j.val) • y ⊗ₜ[K] x}) :
    aeval (splitCasimir hB g.isCompl g.bracket g.bracket) P t =
      (κ * TensorProduct.lift B t) • LieAlgebra.casimirTensor B.flip := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, j, x, hx, y, hy, rfl⟩ := ht
    rw [h i j x hx y hy, map_add, map_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      smul_eq_mul, ← hB.supersymmetric i j x y hx hy]
    congr 1
    ring
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, hs, ht, map_add, mul_add, add_smul]
  | smul c t _ ht => rw [map_smul, ht, map_smul, smul_smul, smul_eq_mul, mul_left_comm]

/-- The eigenvalues of the split Casimir operator on the supersymmetric tensors on which the form
vanishes are the parameters with the opposite sign. -/
theorem eigenvalue_of_supersymmetric (h : HasVogelParameters hB α β γ) {t : L ⊗[K] L}
    (ht : t ∈ Submodule.span K {s | ∃ i j : ZMod 2, ∃ x ∈ g.part i, ∃ y ∈ g.part j,
      s = x ⊗ₜ[K] y + (-1 : K) ^ (i.val * j.val) • y ⊗ₜ[K] x})
    (hBt : TensorProduct.lift B t = 0) (h0 : t ≠ 0) {c : K}
    (hc : splitCasimir hB g.isCompl g.bracket g.bracket t = c • t) :
    c = -α ∨ c = -β ∨ c = -γ := by
  have h1 := aeval_of_mem_span h.symmetric ht
  rw [hBt, mul_zero, zero_smul, aeval_mul_mul_apply] at h1
  simp only [hc, map_smul, smul_smul, ← add_smul] at h1
  have h2 : (c + α) * ((c + β) * (c + γ)) = 0 := by
    rw [← (smul_eq_zero.1 h1).resolve_right h0]
    ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl (eq_neg_of_add_eq_zero_left h3)
  · exact Or.inr ((mul_eq_zero.1 h3).imp eq_neg_of_add_eq_zero_left eq_neg_of_add_eq_zero_left)

/-- If the form is multiplied by `c`, then the parameters are divided by `c`. -/
theorem hasVogelParameters_smul (h : HasVogelParameters hB α β γ) {c : K} (hc : c ≠ 0)
    (hB' : g.IsMetrized (c • B)) : HasVogelParameters hB' (c⁻¹ * α) (c⁻¹ * β) (c⁻¹ * γ) := by
  have h1 : splitCasimir hB' g.isCompl g.bracket g.bracket =
      c⁻¹ • splitCasimir hB g.isCompl g.bracket g.bracket := by
    rw [splitCasimir, splitCasimir, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dualBasis_smul hB.nondegenerate hc, map_smul, TensorProduct.map_smul_right]
  have h2 : LieAlgebra.casimirTensor (c • B).flip = c⁻¹ • LieAlgebra.casimirTensor B.flip := by
    rw [casimirTensor_flip_eq_sum hB'.nondegenerate (Module.finBasis K L),
      casimirTensor_flip_eq_sum hB.nondegenerate (Module.finBasis K L), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dualBasis_smul hB.nondegenerate hc, TensorProduct.tmul_smul]
  refine ⟨fun x y => ?_, fun i j x hx y hy => ?_⟩
  · rw [h.killing, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  · have h3 := h.symmetric i j x hx y hy
    rw [aeval_mul_mul_apply] at h3 ⊢
    rw [h1, h2]
    simp only [LinearMap.smul_apply, map_smul]
    generalize splitCasimir hB g.isCompl g.bracket g.bracket = T at h3 ⊢
    generalize x ⊗ₜ[K] y + (-1 : K) ^ (i.val * j.val) • y ⊗ₜ[K] x = s at h3 ⊢
    calc _ = (c⁻¹ * c⁻¹ * c⁻¹) • (T (T (T s)) + (α + β + γ) • T (T s) +
        (α * β + β * γ + γ * α) • T s + (α * β * γ) • s) := by module
      _ = _ := by
        rw [h3, smul_smul, smul_smul, smul_eq_mul]
        congr 1
        field_simp

end General

section OspOneTwo

/-- The parameters of `osp(1|2)` with the form for which `B(h, h) = 2` are `-2`, `5/2` and `1`. -/
theorem hasVogelParameters_ospOneTwo_iff (α β γ : ℚ) :
    HasVogelParameters isMetrized_ospMetric α β γ ↔
      α + β + γ = 3 / 2 ∧ α * β + β * γ + γ * α = -9 / 2 ∧ α * β * γ = -5 := by
  constructor
  · intro h
    have hh : (![1, 0, 0, 0, 0] : Fin 5 → ℚ) ∈ (ospOneTwo ℚ).part 0 := by
      simp [ospOneTwo, mem_ospPart_zero]
    have he : (![0, 1, 0, 0, 0] : Fin 5 → ℚ) ∈ (ospOneTwo ℚ).part 0 := by
      simp [ospOneTwo, mem_ospPart_zero]
    have hq : (![0, 0, 0, 1, 0] : Fin 5 → ℚ) ∈ (ospOneTwo ℚ).part 1 := by
      simp [ospOneTwo, mem_ospPart_one]
    have h0 := h.killing ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0]
    have h1 := congrArg tensorMatrix (h.symmetric 0 0 _ he _ he)
    have h2 := congrArg tensorMatrix (h.symmetric 0 1 _ hh _ hq)
    rw [supertrace_ospOneTwo] at h0
    rw [aeval_cubic (tensorMatrix_super he he), map_smul, tensorMatrix_casimirTensor,
      ← superMatrix_smul] at h1
    rw [aeval_cubic (tensorMatrix_super hh hq), map_smul, tensorMatrix_casimirTensor,
      ← superMatrix_smul] at h2
    have h1 := congrFun (superMatrix_injective h1) 5
    have h2 := congrFun (superMatrix_injective h2) 3
    simp [superCasimir, ospMetric_apply] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y => ?_, fun i j x hx y hy => tensorMatrix_injective ?_⟩
    · rw [supertrace_ospOneTwo, h1]
      norm_num
    · rw [aeval_cubic (tensorMatrix_super hx hy), map_smul, tensorMatrix_casimirTensor,
        ← superMatrix_smul, h1, h2, h3]
      congr 1
      ext k
      fin_cases k <;> simp [superCasimir, ospMetric_apply] <;> ring

/-- The Vogel parameters of `osp(1|2)`, a Lie superalgebra with odd elements. -/
theorem hasVogelParameters_ospOneTwo :
    HasVogelParameters isMetrized_ospMetric (-2) (5 / 2) 1 :=
  (hasVogelParameters_ospOneTwo_iff _ _ _).2 (by norm_num)

end OspOneTwo

section Cross

/-- The parameters of `sl(2)`, as `ℚ³` with the cross product and the dot product, are all triples
with the sum `-1` in which `1` occurs. -/
theorem hasVogelParameters_crossSuper_iff (α β γ : ℚ) :
    HasVogelParameters isMetrized_dotForm α β γ ↔
      α + β + γ = -1 ∧ (α - 1) * (β - 1) * (γ - 1) = 0 := by
  have key : ∀ x y : Fin 3 → ℚ, tensorMatrix (aeval (splitCasimir isMetrized_dotForm
      crossSuper.isCompl crossSuper.bracket crossSuper.bracket)
        ((X + C α) * (X + C β) * (X + C γ)) (x ⊗ₜ y + y ⊗ₜ x)) =
      (2 * (3 + (α + β + γ) + (α * β + β * γ + γ * α)) * (x ⬝ᵥ y)) • 1 +
        ((α - 1) * (β - 1) * (γ - 1)) • tensorMatrix (x ⊗ₜ y + y ⊗ₜ x) := fun x y => by
    rw [aeval_mul_mul_apply]
    simp only [map_add, map_smul, tensorMatrix_splitCasimir_cross, tensorMatrix_tmul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec_apply, Matrix.trace, Fin.sum_univ_three, dotProduct] <;> ring
  constructor
  · intro h
    have h0 := h.killing ![1, 0, 0] ![1, 0, 0]
    have h1 := congrArg tensorMatrix (h.symmetric 0 0 ![1, 0, 0] trivial ![0, 1, 0] trivial)
    rw [supertrace_crossSuper] at h0
    rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, key, map_smul,
      tensorMatrix_casimirTensor_cross] at h1
    have h1 := congrFun (congrFun h1 0) 1
    simp [dotForm_apply, tensorMatrix_tmul] at h0 h1
    exact ⟨by linarith, by simpa [or_assoc] using h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y => ?_, fun i j x hx y hy => tensorMatrix_injective ?_⟩
    · rw [supertrace_crossSuper, h1]
      norm_num
    · have hi : i.val * j.val = 0 ∨ x = 0 := by
        rcases ZMod.two_eq_zero_or_one i with rfl | rfl
        · simp
        · exact Or.inr (by simpa [crossSuper_part] using hx)
      have h3 : α * β * γ = 3 + (α + β + γ) + (α * β + β * γ + γ * α) := by linarith
      rcases hi with hi | rfl
      · rw [hi, pow_zero, one_smul, key, h2, zero_smul, add_zero, map_smul,
          tensorMatrix_casimirTensor_cross, h3, dotForm_apply]
      · simp

/-- The Vogel parameters of `sl(2)` are not unique. -/
theorem hasVogelParameters_crossSuper (β : ℚ) :
    HasVogelParameters isMetrized_dotForm 1 β (-2 - β) :=
  (hasVogelParameters_crossSuper_iff _ _ _).2 ⟨by ring, by simp⟩

/-- The abelian Lie algebra `ℚ` has the Killing form zero, so that the sum of its parameters is
zero; there is no other condition. -/
theorem hasVogelParameters_lineSuper_iff (α β γ : ℚ) :
    HasVogelParameters isMetrized_lineSuper α β γ ↔ α + β + γ = 0 := by
  have h0 : ∀ x, lineSuper.bracket x = 0 := fun _ => rfl
  constructor
  · intro h
    have h1 := h.killing 1 1
    rw [h0, zero_mul, map_zero, lineForm_apply] at h1
    linarith
  · intro h
    refine ⟨fun x y => by rw [h0, zero_mul, map_zero, h, mul_zero, zero_mul],
      fun i j x hx y hy => ?_⟩
    have hs : ∀ x y : ℚ, x ⊗ₜ[ℚ] y = (x * y) • (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := fun x y => by
      simpa using TensorProduct.smul_tmul_smul x y (1 : ℚ) (1 : ℚ)
    have hi : i.val * j.val = 0 ∨ x = 0 := by
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl
      · simp
      · exact Or.inr (by simpa [lineSuper, LieSuperalgebraB.abelian] using hx)
    rw [splitCasimir_lineSuper, aeval_mul_mul_apply, casimirTensor_line, lineForm_apply]
    rcases hi with hi | rfl
    · rw [hi, hs x y, hs y x]
      simp only [LinearMap.zero_apply, smul_zero, zero_add]
      module
    · simp

end Cross

end Published2.LieSuper.VogelParametersSanity
