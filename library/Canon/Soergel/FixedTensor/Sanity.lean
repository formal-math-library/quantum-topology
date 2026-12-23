import Canon.Soergel.FixedTensor
import Canon.Soergel.Bimodule

/-!
# Tests for `R ⊗ R` over fixed polynomials

* For the exchange of two neighbouring variables the construction is `Soergel.soergel`.
* `1 ⊗ 1` has degree `-1` and lies in homological degree zero; the differential vanishes.
* Over `R` itself (`σ = id`) every variable passes through the tensor sign; for the exchange of two
  variables their sum does and one of them alone does not.
* A translation of the variable does not preserve degrees.
-/

namespace Soergel

namespace FixedTensorTests

open TensorProduct MvPolynomial

/-- The transposition of two neighbouring variables preserves degrees. -/
theorem isDegreePreserving_swapVar (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    IsDegreePreserving (swapVar k n i) :=
  fun a f hf => rename_mem_polyPiece k n _ a f hf

/-- For the transposition of two neighbouring variables the bimodule is `B_i`. -/
theorem fixedTensor_swapVar (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    fixedTensor (swapVar k n i) (isDegreePreserving_swapVar k n i) = soergel k n i :=
  rfl

/-- `1 ⊗ 1` has internal degree `-1` and homological degree zero. -/
theorem one_tmul_one_mem_piece {k : Type} [CommRing k] {n : ℕ}
    (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hσ : IsDegreePreserving σ) :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly σ] (1 : MvPolynomial (Fin n) k) ∈
      (fixedTensor σ hσ).piece (-1) 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then fixedTensorPiece σ (-1 + 1) else ⊥)
  rw [if_pos rfl]
  exact Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n,
    by simpa using one_mem_polyPiece k n, rfl⟩

/-- Away from homological degree zero there is nothing. -/
theorem piece_eq_bot {k : Type} [CommRing k] {n : ℕ}
    (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hσ : IsDegreePreserving σ)
    (a b : ℤ) (hb : b ≠ 0) : (fixedTensor σ hσ).piece a b = ⊥ := by
  change (if b = 0 then fixedTensorPiece σ (a + 1) else ⊥) = ⊥
  rw [if_neg hb]

/-- The differential vanishes. -/
theorem fixedTensor_d {k : Type} [CommRing k] {n : ℕ}
    (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hσ : IsDegreePreserving σ) :
    (fixedTensor σ hσ).d = 0 :=
  rfl

/-- The variables act from the left on the left factor and from the right on the right one. -/
theorem actions_one_tmul_one {k : Type} [CommRing k] {n : ℕ}
    (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hσ : IsDegreePreserving σ)
    (j : Fin n) :
    (fixedTensor σ hσ).xl j ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly σ]
        (1 : MvPolynomial (Fin n) k)) = (X j : MvPolynomial (Fin n) k) ⊗ₜ 1 ∧
      (fixedTensor σ hσ).xr j ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly σ]
        (1 : MvPolynomial (Fin n) k)) = 1 ⊗ₜ (X j : MvPolynomial (Fin n) k) := by
  constructor
  · change ((X j : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly σ] (1 : MvPolynomial (Fin n) k)) *
      (1 ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  · change ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly σ] (X j : MvPolynomial (Fin n) k)) *
      (1 ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]

/-- Over `R` itself every variable passes through the tensor sign. -/
theorem X_tmul_one_of_id {k : Type} [CommRing k] {n : ℕ} (j : Fin n) :
    (X j : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (AlgHom.id k (MvPolynomial (Fin n) k))]
        (1 : MvPolynomial (Fin n) k) = 1 ⊗ₜ (X j : MvPolynomial (Fin n) k) := by
  have h : (⟨X j, rfl⟩ : fixedPoly (AlgHom.id k (MvPolynomial (Fin n) k))) •
      (1 : MvPolynomial (Fin n) k) = X j := mul_one (X j)
  have h2 := TensorProduct.smul_tmul (R := fixedPoly (AlgHom.id k (MvPolynomial (Fin n) k)))
    (⟨X j, rfl⟩ : fixedPoly (AlgHom.id k (MvPolynomial (Fin n) k)))
    (1 : MvPolynomial (Fin n) k) (1 : MvPolynomial (Fin n) k)
  rwa [h] at h2

/-- For the exchange of the two variables of `ℚ[x₀, x₁]` the tensor product is over the symmetric
polynomials: on `1 ⊗ 1` the left and right actions of the sum of the variables agree and those of
the first variable alone do not. -/
theorem fixedTensor_swap_separation
    (hσ : IsDegreePreserving (swapVar ℚ 2 0)) (t : (fixedTensor (swapVar ℚ 2 0) hσ).carrier)
    (ht : t = ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[fixedPoly (swapVar ℚ 2 0)]
      (1 : MvPolynomial (Fin 2) ℚ))) :
    (fixedTensor (swapVar ℚ 2 0) hσ).xl 0 t + (fixedTensor (swapVar ℚ 2 0) hσ).xl 1 t =
        (fixedTensor (swapVar ℚ 2 0) hσ).xr 0 t + (fixedTensor (swapVar ℚ 2 0) hσ).xr 1 t ∧
      (fixedTensor (swapVar ℚ 2 0) hσ).xl 0 t ≠ (fixedTensor (swapVar ℚ 2 0) hσ).xr 0 t := by
  subst ht
  rw [(actions_one_tmul_one _ hσ 0).1, (actions_one_tmul_one _ hσ 0).2,
    (actions_one_tmul_one _ hσ 1).1, (actions_one_tmul_one _ hσ 1).2]
  have h0 : swapVar ℚ 2 0 (X 0) = X 1 := by simp [swapVar, lo, hi]
  have h1 : swapVar ℚ 2 0 (X 1) = X 0 := by simp [swapVar, lo, hi]
  refine ⟨?_, fun h => ?_⟩
  · change (X 0 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[fixedPoly (swapVar ℚ 2 0)]
      (1 : MvPolynomial (Fin 2) ℚ) + X 1 ⊗ₜ 1 = 1 ⊗ₜ X 0 + 1 ⊗ₜ X 1
    refine (TensorProduct.add_tmul _ _ _).symm.trans (Eq.trans ?_ (TensorProduct.tmul_add _ _ _))
    have hs : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ∈ fixedPoly (swapVar ℚ 2 0) :=
      mem_fixedPoly.2 (by rw [map_add, h0, h1, add_comm])
    have h2 := TensorProduct.smul_tmul (R := fixedPoly (swapVar ℚ 2 0))
      (⟨_, hs⟩ : fixedPoly (swapVar ℚ 2 0))
      (1 : MvPolynomial (Fin 2) ℚ) (1 : MvPolynomial (Fin 2) ℚ)
    simpa [Subalgebra.smul_def] using h2
  · let β : MvPolynomial (Fin 2) ℚ →+ MvPolynomial (Fin 2) ℚ →+ MvPolynomial (Fin 2) ℚ :=
      { toFun := fun f =>
          { toFun := fun g => f * swapVar ℚ 2 0 g
            map_zero' := by simp
            map_add' := fun x y => by simp [mul_add] }
        map_zero' := by ext g; simp
        map_add' := fun x y => by ext g; simp [add_mul] }
    have hβ : ∀ (r : fixedPoly (swapVar ℚ 2 0)) (f g : MvPolynomial (Fin 2) ℚ),
        β (r • f) g = β f (r • g) := fun r f g => by
      change (r.1 * f) * swapVar ℚ 2 0 g = f * swapVar ℚ 2 0 (r.1 * g)
      rw [map_mul, mem_fixedPoly.1 r.2]
      ring
    have h2 := congrArg (TensorProduct.liftAddHom β hβ) h
    change (X 0 : MvPolynomial (Fin 2) ℚ) * swapVar ℚ 2 0 1 = 1 * swapVar ℚ 2 0 (X 0) at h2
    rw [map_one, mul_one, one_mul, h0] at h2
    exact absurd (X_injective h2) (by decide)

/-- A translation of the variable does not preserve degrees. -/
theorem not_isDegreePreserving_translation :
    ¬ IsDegreePreserving (aeval (fun j : Fin 1 => (X j + 1 : MvPolynomial (Fin 1) ℚ))) := by
  intro h
  have h1 := h 2 (X 0) (X_mem_polyPiece ℚ 1 0)
  rw [aeval_X, polyPiece, mem_weightedHomogeneousSubmodule] at h1
  have h2 := h1.coeff_eq_zero (0 : Fin 1 →₀ ℕ) (by simp [Finsupp.weight_apply])
  rw [coeff_add, coeff_X', coeff_one] at h2
  simp at h2

end FixedTensorTests

end Soergel
