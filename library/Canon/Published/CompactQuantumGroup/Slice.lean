import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice

/-!
# Slice maps of bounded functionals

A bounded functional on a unital C*-algebra can be applied to one leg of a minimal tensor product.
The resulting map is bounded by the norm of the functional.

## Main definitions

* `sliceLeft φ`, `sliceRight φ`: the slice maps `φ ⊗ id` and `id ⊗ φ`.
* `prodDual φ ψ`: the functional `φ ⊗ ψ`.
* `homCLM f`: a `*`-homomorphism as a continuous linear map.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace CStarAlgebra
open CStarMinTensor

universe u

namespace Published.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The map `a ⊗ b ↦ φ a • b` on the algebraic tensor product. -/
def algSlice (φ : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap ∘ₗ φ.rTensor B

theorem algSlice_tmul (φ : A →ₗ[ℂ] ℂ) (a : A) (b : B) : algSlice φ (a ⊗ₜ[ℂ] b) = φ a • b := by
  simp [algSlice]

/-- The norm of an element of a C*-algebra is attained in a representation on a Hilbert space. -/
theorem exists_inner_eq_norm_sq (b : B) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (η ξ : K),
      ‖ξ‖ ≤ 1 ∧ ‖η‖ = ‖b‖ ∧ ⟪η, ρ b ξ⟫_ℂ = (‖b‖ : ℂ) ^ 2 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨PUnit, inferInstance, inferInstance, inferInstance, (CStarRepPair.trivial B B).left,
      0, 0, by simp, ?_, ?_⟩ <;> rw [Subsingleton.elim b 0] <;> simp
  · let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    have : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    obtain ⟨K, _, _, _, ρ, ξ, hξ, h⟩ := CStarAlgebra.exists_unit_vector_norm_apply b
    refine ⟨K, inferInstance, inferInstance, inferInstance, ρ, ρ b ξ, ξ, hξ, h, ?_⟩
    rw [inner_self_eq_norm_sq_to_K, h]
    rfl

/-- The slice of a bounded functional is bounded for the spatial norm. -/
theorem norm_algSlice_le (φ : StrongDual ℂ A) (x : A ⊗[ℂ] B) :
    ‖algSlice φ.toLinearMap x‖ ≤ ‖φ‖ * ‖ofAlgTensor A B x‖ := by
  obtain ⟨K, _, _, _, ρ, η, ξ, hξ, hη, hb⟩ := exists_inner_eq_norm_sq (algSlice φ.toLinearMap x)
  let ω : B →ₗ[ℂ] ℂ :=
    { toFun := fun b => ⟪η, ρ b ξ⟫_ℂ
      map_add' := fun b c => by simp [inner_add_right]
      map_smul' := fun c b => by simp [inner_smul_right] }
  let R : A ⊗[ℂ] B →ₗ[ℂ] A := (TensorProduct.rid ℂ A).toLinearMap ∘ₗ ω.lTensor A
  have hR : ∀ a b, R (a ⊗ₜ b) = ω b • a := fun a b => by simp [R]
  have h1 : ∀ y, ω (algSlice φ.toLinearMap y) = φ (R y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [algSlice_tmul, hR, mul_comm]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  obtain ⟨H, _, _, _, π, θ, ζ, hζ, hθ, ha⟩ := exists_inner_eq_norm_sq (R x)
  set P : CStarRepPair A B := { H := H, K := K, left := π, right := ρ }
  have h2 : ∀ y, ⟪θ, π (R y) ζ⟫_ℂ = ⟪(θ ⊗ₜ η : P.H ⊗[ℂ] P.K), P.tensorHom y (ζ ⊗ₜ ξ)⟫_ℂ := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hR, map_smul, smul_apply, inner_smul_right, mul_comm]
      refine Eq.trans ?_ (congrArg _ (P.tensorHom_tmul_apply a b ζ ξ)).symm
      exact (TensorProduct.inner_tmul (𝕜 := ℂ) θ (π a ζ) η (ρ b ξ)).symm
    | add y z hy hz => simp only [map_add, add_apply, inner_add_right, hy, hz]
  have h3 : ‖R x‖ ≤ ‖algSlice φ.toLinearMap x‖ * ‖ofAlgTensor A B x‖ := by
    have h : ‖R x‖ ^ 2 ≤ ‖algSlice φ.toLinearMap x‖ * ‖ofAlgTensor A B x‖ * ‖R x‖ := by
      have h4 : ‖R x‖ ^ 2 = ‖⟪θ, π (R x) ζ⟫_ℂ‖ := by rw [ha]; simp
      rw [h4, h2]
      refine (norm_inner_le_norm (𝕜 := ℂ) (θ ⊗ₜ η : P.H ⊗[ℂ] P.K) _).trans ?_
      refine (mul_le_mul_of_nonneg_left ((P.tensorHom x).le_opNorm _) (norm_nonneg _)).trans ?_
      rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hθ, hη]
      calc ‖R x‖ * ‖algSlice φ.toLinearMap x‖ * (‖P.tensorHom x‖ * (‖ζ‖ * ‖ξ‖))
          ≤ ‖R x‖ * ‖algSlice φ.toLinearMap x‖ * (‖ofAlgTensor A B x‖ * (1 * 1)) := by
            gcongr
            exact norm_tensorHom_le P x
        _ = ‖algSlice φ.toLinearMap x‖ * ‖ofAlgTensor A B x‖ * ‖R x‖ := by ring
    rcases (norm_nonneg (R x)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [sq] at h
      exact le_of_mul_le_mul_right h h0
  have h5 : ‖algSlice φ.toLinearMap x‖ ^ 2 ≤
      ‖φ‖ * ‖ofAlgTensor A B x‖ * ‖algSlice φ.toLinearMap x‖ := by
    have h6 : ‖algSlice φ.toLinearMap x‖ ^ 2 = ‖φ (R x)‖ := by
      rw [← h1 x]
      change _ = ‖⟪η, ρ (algSlice φ.toLinearMap x) ξ⟫_ℂ‖
      rw [hb]; simp
    rw [h6]
    refine (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq ?_)
    ring
  rcases (norm_nonneg (algSlice φ.toLinearMap x)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [sq] at h5
    exact le_of_mul_le_mul_right h5 h0

/-- The slice map `φ ⊗ id` of a bounded functional: the continuous extension of
`a ⊗ b ↦ φ a • b` to the minimal tensor product. -/
def sliceLeft (φ : StrongDual ℂ A) : CStarMinTensor A B →L[ℂ] B :=
  (algSlice φ.toLinearMap).extendOfNorm (ofAlgTensor A B).toAlgHom.toLinearMap

/-- The value `(φ ⊗ id) (a ⊗ b) = φ a • b`. -/
@[simp]
theorem sliceLeft_tmul (φ : StrongDual ℂ A) (a : A) (b : B) : sliceLeft φ (tmul a b) = φ a • b :=
  (LinearMap.extendOfNorm_eq (e := (ofAlgTensor A B).toAlgHom.toLinearMap) denseRange_ofAlgTensor
    ⟨‖φ‖, norm_algSlice_le φ⟩ (a ⊗ₜ b)).trans (algSlice_tmul _ a b)

/-- The slice map `id ⊗ φ` of a bounded functional, `a ⊗ b ↦ φ b • a`. -/
def sliceRight (φ : StrongDual ℂ B) : CStarMinTensor A B →L[ℂ] A :=
  (sliceLeft φ).comp swapCLM

/-- The value `(id ⊗ φ) (a ⊗ b) = φ b • a`. -/
@[simp]
theorem sliceRight_tmul (φ : StrongDual ℂ B) (a : A) (b : B) : sliceRight φ (tmul a b) = φ b • a := by
  rw [sliceRight, ContinuousLinearMap.comp_apply, swapCLM_apply, swap_tmul, sliceLeft_tmul]

/-- The functional `φ ⊗ ψ` on the minimal tensor product, `a ⊗ b ↦ φ a * ψ b`. -/
def prodDual (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B) : StrongDual ℂ (CStarMinTensor A B) :=
  ψ.comp (sliceLeft φ)

/-- The value `(φ ⊗ ψ) (a ⊗ b) = φ a * ψ b`. -/
@[simp]
theorem prodDual_tmul (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B) (a : A) (b : B) :
    prodDual φ ψ (tmul a b) = φ a * ψ b := by
  simp [prodDual]

/-- A `*`-homomorphism of C*-algebras as a continuous linear map. -/
def homCLM (f : A →⋆ₐ[ℂ] B) : A →L[ℂ] B := ⟨f.toAlgHom.toLinearMap, map_continuous f⟩

theorem homCLM_apply (f : A →⋆ₐ[ℂ] B) (a : A) : homCLM f a = f a := rfl

end Published.CompactQuantumGroup

end
