import Canon.Lemmas.QuantumGroup.SUqGenerator
import Canon.Published.CompactQuantumGroup.CoefficientAlgebra.Sanity
import Canon.Published.CompactQuantumGroup.CounitAntipode
import Canon.QuantumGroup.SUq.Sanity
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Tests of the counit and the antipode of a compact quantum group

* With the counit and the antipode the coefficient algebra is a Hopf algebra, and they are the only
  maps with their laws. The counit is a `*`-homomorphism, and `S (S(a)*)* = a`.
* For the functions on a finite group `ε f = f 1` and `S f (x) = f (x⁻¹)`.
* In `SU_q(2)` the antipode sends `γ` to `-q γ`, so that its square is not the identity for
  `q² ≠ 1`.
-/

noncomputable section

open scoped TensorProduct
open CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup.CounitAntipodeSanity

section General

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- Property. The counit law `∑ ε(a₁) a₂ = a` on coefficients. -/
theorem sum_counit_smul (hΔ : IsCompactQuantumGroup Δ) {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
    (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m) :
    ∑ k, counit hΔ (coefficient hΔ hv i k) • coefficient hΔ hv k j = coefficient hΔ hv i j := by
  simp [counit_coefficient]

/-- Property. The antipode law `∑ S(a₁) a₂ = ε(a) 1` on coefficients. -/
theorem sum_antipode_mul (hΔ : IsCompactQuantumGroup Δ) {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
    (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m) :
    ∑ k, antipode hΔ (coefficient hΔ hv i k) * coefficient hΔ hv k j = if i = j then 1 else 0 := by
  simp [antipode_coefficient, sum_star_coefficient_mul]

/-- Property. The counit is multiplicative. -/
theorem counit_mul (hΔ : IsCompactQuantumGroup Δ) (a b : coefficientAlgebra hΔ) :
    counit hΔ (a * b) = counit hΔ a * counit hΔ b := by
  obtain ⟨ε, hε⟩ := exists_algHom_eq_counit hΔ
  simp [← hε]

/-- Property. The counit is compatible with the adjoint. -/
theorem counit_star (hΔ : IsCompactQuantumGroup Δ) (a : coefficientAlgebra hΔ) :
    counit hΔ (star a) = star (counit hΔ a) := by
  let f : coefficientAlgebra hΔ →ₗ[ℂ] ℂ :=
    { toFun := fun a => star (counit hΔ (star a))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  obtain ⟨ε, hε⟩ := exists_algHom_eq_counit hΔ
  have h₁ : ∀ a, ε a = counit hΔ a := fun a => LinearMap.congr_fun hε a
  have h := LinearMap.congr_fun (linearMap_ext (f := f) (g := counit hΔ) fun m v hv i j => by
    have h := congrArg ε (sum_coefficient_mul_star hΔ hv j i)
    simp only [map_sum, h₁, counit_mul, counit_coefficient, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    change star (counit hΔ (star _)) = _
    rw [h, counit_coefficient, ← h₁, apply_ite ε, map_one, map_zero, apply_ite star, star_one,
      star_zero]
    simp only [eq_comm]) a
  exact (star_star _).symm.trans (congrArg star h)

/-- Property. The antipode and the adjoint satisfy `S (S(a)*)* = a`. -/
theorem star_antipode_star_antipode (hΔ : IsCompactQuantumGroup Δ) (a : coefficientAlgebra hΔ) :
    star (antipode hΔ (star (antipode hΔ a))) = a := by
  let f : coefficientAlgebra hΔ →ₗ[ℂ] coefficientAlgebra hΔ :=
    { toFun := fun a => star (antipode hΔ (star (antipode hΔ a)))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  exact LinearMap.congr_fun (linearMap_ext (f := f) (g := LinearMap.id) fun m v hv i j => by
    simp [f, antipode_coefficient]) a

/-- Property. With the comultiplication, the counit and the antipode the coefficient algebra is a
Hopf algebra. -/
abbrev hopfAlgebra (hΔ : IsCompactQuantumGroup Δ) : HopfAlgebra ℂ (coefficientAlgebra hΔ) where
  comul := (comul hΔ).toAlgHom.toLinearMap
  counit := counit hΔ
  coassoc := linearMap_ext fun m v hv i j => by
    simpa [comul_coefficient, TensorProduct.sum_tmul, TensorProduct.tmul_sum] using
      Finset.sum_comm
  rTensor_counit_comp_comul := linearMap_ext fun m v hv i j => by
    simp [comul_coefficient, counit_coefficient, TensorProduct.ite_tmul]
  lTensor_counit_comp_comul := linearMap_ext fun m v hv i j => by
    simp [comul_coefficient, counit_coefficient, TensorProduct.tmul_ite]
  counit_one := by
    obtain ⟨ε, hε⟩ := exists_algHom_eq_counit hΔ
    exact hε ▸ map_one ε
  mul_compr₂_counit := by
    obtain ⟨ε, hε⟩ := exists_algHom_eq_counit hΔ
    ext
    simp [← hε]
  comul_one := map_one (comul hΔ)
  mul_compr₂_comul := by
    ext
    simp
  antipode := antipode hΔ
  mul_antipode_rTensor_comul := linearMap_ext fun m v hv i j => by
    simp [comul_coefficient, counit_coefficient, antipode_coefficient, sum_star_coefficient_mul]
  mul_antipode_lTensor_comul := linearMap_ext fun m v hv i j => by
    simp [comul_coefficient, counit_coefficient, antipode_coefficient, sum_coefficient_mul_star]

/-- Property. The counit is the only linear functional with `(ε ⊗ id) Δ = id`. -/
theorem eq_counit (hΔ : IsCompactQuantumGroup Δ) (ε : coefficientAlgebra hΔ →ₗ[ℂ] ℂ)
    (h : ∀ a, TensorProduct.lid ℂ _ (ε.rTensor _ (comul hΔ a)) = a) : ε = counit hΔ := by
  let _ := hopfAlgebra hΔ
  refine LinearMap.ext fun a => ?_
  have h₁ : ε ∘ₗ (TensorProduct.rid ℂ _).toLinearMap ∘ₗ (counit hΔ).lTensor _ =
      counit hΔ ∘ₗ (TensorProduct.lid ℂ _).toLinearMap ∘ₗ ε.rTensor _ :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  have h₂ : (counit hΔ).lTensor _ (comul hΔ a) = a ⊗ₜ 1 := Coalgebra.lTensor_counit_comul a
  have h₃ := LinearMap.congr_fun h₁ (comul hΔ a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h₂, h, TensorProduct.rid_tmul,
    one_smul] at h₃
  exact h₃

/-- Property. The antipode is the only linear map with `∑ S a₁ a₂ = ε(a) 1`. -/
theorem eq_antipode (hΔ : IsCompactQuantumGroup Δ)
    (S : coefficientAlgebra hΔ →ₗ[ℂ] coefficientAlgebra hΔ)
    (h : ∀ a, LinearMap.mul' ℂ _ (S.rTensor _ (comul hΔ a)) = counit hΔ a • 1) :
    S = antipode hΔ := by
  refine linearMap_ext fun m v hv i l => ?_
  have h₁ : ∀ i j, ∑ k, S (coefficient hΔ hv i k) * coefficient hΔ hv k j =
      if i = j then 1 else 0 := fun i j => by
    simpa [comul_coefficient, counit_coefficient] using h (coefficient hΔ hv i j)
  calc S (coefficient hΔ hv i l)
      = ∑ k, S (coefficient hΔ hv i k) *
          ∑ j, coefficient hΔ hv k j * star (coefficient hΔ hv l j) := by
        simp [sum_coefficient_mul_star]
    _ = ∑ j, (∑ k, S (coefficient hΔ hv i k) * coefficient hΔ hv k j) *
          star (coefficient hΔ hv l j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp [h₁, antipode_coefficient]

end General

/-! ## Functions on a finite group -/

section FiniteGroup

open FinitePoints StandardForms.CompactQuantumGroupSanity

variable {M : Type} [Fintype M] [DecidableEq M] [Group M]

/-- The functions on a finite group are a compact quantum group. -/
theorem isCompactQuantumGroup_group :
    IsCompactQuantumGroup (FinitePoints.comul fun x y : M => x * y) :=
  isCompactQuantumGroup_of_group mul_assoc mul_right_injective mul_left_injective

/-- The coefficients of a corepresentation at a product are given by the product of matrices. -/
theorem corep_mul {m : ℕ} {v : Matrix (Fin m) (Fin m) (M → ℂ)}
    (hv : IsUnitaryCorepMatrix (FinitePoints.comul fun x y : M => x * y) v) (x y : M)
    (i j : Fin m) : v i j (x * y) = ∑ k, v i k x * v k j y := by
  have h := congrArg (prodState (point x) (point y)) (hv.comul_apply i j)
  rw [prodState_comul, map_sum] at h
  simp only [prodState_tmul (isState_point x)] at h
  exact h

/-- The values of a unitary corepresentation are unitary. -/
theorem corep_mul_star {m : ℕ} {v : Matrix (Fin m) (Fin m) (M → ℂ)}
    (hv : IsUnitaryCorepMatrix (FinitePoints.comul fun x y : M => x * y) v) (x : M) (i j : Fin m) :
    ∑ k, v i k x * star (v j k x) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (congrFun (Unitary.mem_iff.1 hv.mem_unitary).2 i) j) x
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_apply] at h
  split_ifs at h ⊢ <;> exact h

/-- At the unit a corepresentation is the identity matrix. -/
theorem corep_one {m : ℕ} {v : Matrix (Fin m) (Fin m) (M → ℂ)}
    (hv : IsUnitaryCorepMatrix (FinitePoints.comul fun x y : M => x * y) v) (i l : Fin m) :
    v i l 1 = if i = l then 1 else 0 := by
  calc v i l 1
      = ∑ k, v i k 1 * ∑ j, v k j 1 * star (v l j 1) := by
        simp only [corep_mul_star hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
    _ = ∑ j, (∑ k, v i k 1 * v k j 1) * star (v l j 1) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp only [← corep_mul hv, mul_one, corep_mul_star hv]

/-- At an inverse a corepresentation is the adjoint matrix. -/
theorem corep_inv {m : ℕ} {v : Matrix (Fin m) (Fin m) (M → ℂ)}
    (hv : IsUnitaryCorepMatrix (FinitePoints.comul fun x y : M => x * y) v) (x : M) (i l : Fin m) :
    v i l x⁻¹ = star (v l i x) := by
  calc v i l x⁻¹
      = ∑ k, v i k x⁻¹ * ∑ j, v k j x * star (v l j x) := by
        simp only [corep_mul_star hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
    _ = ∑ j, (∑ k, v i k x⁻¹ * v k j x) * star (v l j x) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [← corep_mul hv, corep_one hv]

/-- The value of a coefficient at a point. -/
def value (x : M) : coefficientAlgebra (isCompactQuantumGroup_group (M := M)) →ₗ[ℂ] ℂ :=
  LinearMap.proj x ∘ₗ (coefficientAlgebra isCompactQuantumGroup_group).subtype.toAlgHom.toLinearMap

/-- Example. The counit of the functions on a finite group is the value at the unit. -/
theorem counit_group : counit (isCompactQuantumGroup_group (M := M)) = value 1 :=
  linearMap_ext fun _ _ hv i j => (counit_coefficient _ hv i j).trans (corep_one hv i j).symm

/-- Example. The antipode of the functions on a finite group is `S f (x) = f (x⁻¹)`. -/
theorem antipode_group (x : M) :
    value x ∘ₗ antipode isCompactQuantumGroup_group = value x⁻¹ :=
  linearMap_ext fun _ _ hv i j => (congrArg (value x) (antipode_coefficient _ hv i j)).trans
    (corep_inv hv x i j).symm

end FiniteGroup

/-! ## The quantum group `SU_q(2)` -/

section SUq

open StandardForms.CompactQuantumGroupSanity

variable (q : ℝ) (hq : q ≠ 0)

/-- The fundamental corepresentation of `SU_q(2)`. -/
theorem isUnitaryCorepMatrix_SUq : IsUnitaryCorepMatrix (SUq q hq).comul (SUq q hq).fund :=
  ⟨(SUq q hq).fund_mem_unitary, (SUq q hq).comul_fund⟩

/-- The generator `γ` of `SU_q(2)` as a coefficient. -/
def gamma : coefficientAlgebra (isCompactQuantumGroup_SUq q hq) :=
  coefficient _ (isUnitaryCorepMatrix_SUq q hq) 1 0

/-- Value. The antipode of `SU_q(2)` sends `γ` to `-q γ`. -/
theorem antipode_gamma : antipode _ (gamma q hq) = -((q : ℂ) • gamma q hq) := by
  refine (antipode_coefficient _ (isUnitaryCorepMatrix_SUq q hq) 1 0).trans (Subtype.ext ?_)
  change star ((SUq q hq).fund 0 1) = -((q : ℂ) • SUqSanity.gamma q hq)
  rw [(SUqSanity.fund_shape q hq).1, star_neg, star_smul, star_star, Complex.star_def,
    Complex.conj_ofReal]

/-- Value. The square of the antipode of `SU_q(2)` multiplies `γ` by `q²`. -/
theorem antipode_antipode_gamma :
    antipode _ (antipode _ (gamma q hq)) = ((q : ℂ) ^ 2) • gamma q hq := by
  simp [antipode_gamma, smul_smul, sq, -Complex.coe_smul]

/-- Non-example. For `q² ≠ 1` the antipode of `SU_q(2)` is not an involution. -/
theorem antipode_comp_antipode_ne (h : q ^ 2 ≠ 1) :
    antipode (isCompactQuantumGroup_SUq q hq) ∘ₗ antipode _ ≠ LinearMap.id := fun h' => by
  have h₁ := (antipode_antipode_gamma q hq).symm.trans (LinearMap.congr_fun h' (gamma q hq))
  have h₂ : ((q : ℂ) ^ 2 - 1) • gamma q hq = 0 := by
    rw [sub_smul, one_smul, h₁]
    exact sub_self _
  rcases smul_eq_zero.1 h₂ with h₃ | h₃
  · exact h (by exact_mod_cast sub_eq_zero.1 h₃)
  · exact UnitaryCorep.fund_SUq_one_zero_ne_zero q hq (congrArg Subtype.val h₃)

end SUq

end Published.CompactQuantumGroup.CounitAntipodeSanity

end
