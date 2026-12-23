import Canon.Published3.Hopf.BraidingMap
import Canon.Hopf.FDRep.RMatrixBraiding
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the braiding map of a two-tensor

The map of `a ⊗ b` sends `x ⊗ y` to `b y ⊗ a x`, that of `1 ⊗ 1` is the flip, and the composite of
two of them is the action of `R₂₁ R'`.  For a universal R-matrix the map is the official braiding
`Hopf.FDRep.rMatrixBraiding`, a homomorphism of representations.  For Sweedler's Hopf algebra the
map of `1 ⊗ 1`, which is not a universal R-matrix, is not one.  On matrix units the value tells the
first leg of the two-tensor from the second.
-/

namespace Published3.BraidingMapSanity

open TensorProduct Hopf

universe u v

section Algebra

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Value. The braiding map of `a ⊗ b` sends `x ⊗ y` to `b y ⊗ a x`. -/
theorem braidingMap_tmul_tmul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (a b : A)
    (x : V) (y : W) : braidingMap ρ σ (a ⊗ₜ b) (x ⊗ₜ y) = σ b y ⊗ₜ[k] ρ a x :=
  rfl

/-- Value. The braiding map of `∑ aᵢ ⊗ bᵢ` sends `x ⊗ y` to `∑ bᵢ y ⊗ aᵢ x`. -/
theorem braidingMap_sum_tmul {ι : Type*} (s : Finset ι) (a b : ι → A)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (x : V) (y : W) :
    braidingMap ρ σ (∑ i ∈ s, a i ⊗ₜ b i) (x ⊗ₜ y) = ∑ i ∈ s, σ (b i) y ⊗ₜ[k] ρ (a i) x := by
  rw [map_sum, LinearMap.sum_apply]
  rfl

/-- Value. The braiding map of `1 ⊗ 1` is the flip. -/
theorem braidingMap_one (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidingMap ρ σ 1 = (TensorProduct.comm k V W).toLinearMap := by
  ext x y
  change σ 1 y ⊗ₜ[k] ρ 1 x = y ⊗ₜ x
  rw [map_one, map_one]
  rfl

/-- Property. The composite of two braiding maps is the action of a two-tensor: on `x ⊗ y` the maps
of `a ⊗ b` and then of `c ⊗ d` give `d a x ⊗ c b y`. -/
theorem braidingMap_braidingMap_tmul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (a b c d : A) (x : V) (y : W) :
    braidingMap σ ρ (c ⊗ₜ d) (braidingMap ρ σ (a ⊗ₜ b) (x ⊗ₜ y)) =
      ρ (d * a) x ⊗ₜ[k] σ (c * b) y := by
  rw [map_mul, map_mul]
  rfl

/-- Property. The braiding maps are natural in both modules. -/
theorem braidingMap_natural {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (R : A ⊗[k] A) {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    {ρ' : A →ₐ[k] Module.End k V'} {σ' : A →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'}
    {g : W →ₗ[k] W'} (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) :
    braidingMap ρ' σ' R ∘ₗ TensorProduct.map f g = TensorProduct.map g f ∘ₗ braidingMap ρ σ R :=
  braidMap_natural R hf hg

end Algebra

section Matrix

/-- Example. The algebra of `2 × 2` matrices acts on the column vectors with the basis `e₀`, `e₁`.
For the matrix units `E₀₁` and `E₁₁` the braiding map of `E₀₁ ⊗ E₁₁` sends `e₁ ⊗ e₁` to
`e₁ ⊗ e₀`. -/
theorem braidingMap_matrix_single :
    braidingMap (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom
        (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom
        (Matrix.single 0 1 1 ⊗ₜ Matrix.single 1 1 1)
        ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℚ)) =
      (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) := by
  have h (i : Fin 2) : (Matrix.single i 1 1 : Matrix (Fin 2) (Fin 2) ℚ).col 1 = Pi.single i 1 := by
    ext j
    simp [Matrix.single_apply, Pi.single_apply, eq_comm]
  rw [braidingMap_tmul_tmul]
  simp [h]

end Matrix

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- Link. For a universal R-matrix `R` and two finite-dimensional representations the braiding map
of `R` is the linear map under the braiding determined by `R`. -/
theorem braidingMap_eq_rMatrixBraiding (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    braidingMap X.ρ Y.ρ R = (FDRep.rMatrixBraiding hR X Y).hom.1 :=
  rfl

/-- Property. The braiding map of a universal R-matrix is a homomorphism of representations from
`V ⊗ W` to `W ⊗ V`. -/
theorem isRepHom_braidingMap {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (hR : IsUniversalRMatrix k R) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (braidingMap ρ σ R) :=
  isRepHom_braidMap hR ρ σ

/-- A two-tensor of `A` acts on `1 ⊗ 1` in the tensor square of the regular representation by giving
itself. -/
theorem extTensorRep_lmul_one_tmul_one (t : A ⊗[k] A) :
    extTensorRep (Algebra.lmul k A) (Algebra.lmul k A) t (1 ⊗ₜ 1) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    change (a * 1) ⊗ₜ[k] (b * 1) = a ⊗ₜ b
    rw [mul_one, mul_one]

/-- Counterexample. For a two-tensor that is not a universal R-matrix the braiding map need not be a
homomorphism of representations: that of `1 ⊗ 1`, the flip, is not one on the tensor square of the
regular representation of Sweedler's Hopf algebra. -/
theorem not_isRepHom_braidingMap_one_sweedler :
    ¬ IsRepHom (tensorRep (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)))
      (tensorRep (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)))
      (braidingMap (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)) 1) := by
  intro h
  have h1 := LinearMap.congr_fun (h Sweedler.x) (1 ⊗ₜ 1)
  rw [braidingMap_one, LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_eq_extTensorRep,
    extTensorRep_lmul_one_tmul_one] at h1
  exact Sweedler.comm_comul_x_ne one_ne_zero (h1.trans (extTensorRep_lmul_one_tmul_one _))

end Hopf

end Published3.BraidingMapSanity
