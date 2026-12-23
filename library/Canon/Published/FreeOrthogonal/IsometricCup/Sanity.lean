import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.Lemmas.CategoryTheory.Dagger.GradedLinesPivotal
import Canon.Models.HilbZ2
import Canon.Published.FreeOrthogonal.IsometricCup
import Canon.Published.QuantumGroup.FreeOrthogonalCup
import Mathlib

/-!
# Tests for isometric cups

* The object of an isometric cup with constant different from zero is its own conjugate.
* In the category of finite-dimensional Hilbert spaces with orthonormal bases, the vector
  `∑ i, e_i ⊗ F e_i` of an invertible matrix `F` is an isometric cup with constant `β` exactly when
  `F` is a normalised parameter of a free orthogonal quantum group with constant `β`.
* On `ℂ²` the symmetric unit vector `(e₁ ⊗ e₁ + e₂ ⊗ e₂) / √2` has the constant `1 / 2` and the
  antisymmetric one `(e₁ ⊗ e₂ - e₂ ⊗ e₁) / √2` has the constant `-1 / 2`.
* The unit vector `e₁ ⊗ e₂` has the constant `0`, and `e₁ ⊗ e₁ + e₂ ⊗ e₂` is not a unit vector.
* For the line of degree `1` graded by `ℤ/2`, the morphism with scalar `1` is an isometric cup with
  constant `1`, and the morphism with scalar `2` is none.
-/

namespace Published.FreeOrthogonal

namespace IsometricCupSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- Property. The object of an isometric cup `t` with constant `β ≠ 0` is its own conjugate: `t` and
`β⁻¹ t` solve the conjugate equations. -/
theorem conjugateEquations [IsStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X : C}
    {t : 𝟙_ C ⟶ X ⊗ X} {β : ℝ} (h : IsIsometricCup t β) (h₀ : β ≠ 0) :
    ConjugateEquations t ((β : ℂ)⁻¹ • t) := by
  have hβ : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  constructor
  · rw [IsStarCategory.dagger_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      Linear.comp_smul, h.snake, smul_smul]
    simp [hβ]
  · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, h.snake, smul_smul, inv_mul_cancel₀ hβ,
      one_smul]

/-- Property. The constant of an isometric cup of an object different from zero is unique. -/
theorem constant_unique {X : C} (hX : 𝟙 X ≠ 0) {t : 𝟙_ C ⟶ X ⊗ X} {β γ : ℝ}
    (h : IsIsometricCup t β) (h' : IsIsometricCup t γ) : β = γ := by
  have h₁ := h.snake.symm.trans h'.snake
  have h₂ := congrArg (fun f => (ρ_ X).inv ≫ f ≫ (λ_ X).hom) h₁
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at h₂
  exact Complex.ofReal_injective (smul_left_injective ℂ hX h₂)

end General

section Matrices

open HilbZ2 HilbZ2.HMat Matrix

variable {n : ℕ}

/-- The vector `∑ i, e_i ⊗ F e_i` of the tensor square of `ℂⁿ`, as a morphism of the category of
finite-dimensional Hilbert spaces with orthonormal bases. -/
def cupVector (F : Matrix (Fin n) (Fin n) ℂ) : 𝟙_ HMat ⟶ (⟨Fin n⟩ : HMat) ⊗ ⟨Fin n⟩ :=
  fun _ p => F p.2 p.1

/-- The squared norm of `∑ i, e_i ⊗ F e_i` is `Tr (F* F)`. -/
theorem cupVector_comp_dagger (F : Matrix (Fin n) (Fin n) ℂ) :
    (cupVector F ≫ (cupVector F)†) PUnit.unit PUnit.unit = (F.conjTranspose * F).trace := by
  rw [HMat.comp_apply, sum_tensor, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The composite of `1 ⊗ t` and `t† ⊗ 1` for `t = ∑ i, e_i ⊗ F e_i` has the matrix `F F̄`. -/
theorem cupVector_snake_apply (F : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ((⟨Fin n⟩ : HMat) ◁ cupVector F ≫ (α_ _ _ _).inv ≫ (cupVector F)† ▷ (⟨Fin n⟩ : HMat))
      (i, PUnit.unit) (PUnit.unit, j) = (F * F.map star) j i := by
  rw [HMat.comp_apply, sum_tensor, mul_apply]
  refine (Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun p _ => ?_) fun h =>
    absurd (Finset.mem_univ i) h).trans ?_
  · rw [whiskerLeft_def, kron_apply, HMat.id_apply, if_neg (Ne.symm ha), zero_mul, zero_mul]
  · rw [sum_tensor]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Finset.sum_eq_single j (fun b _ hb => ?_) fun h =>
      absurd (Finset.mem_univ j) h).trans ?_
    · rw [associator_inv, perm_comp_apply, whiskerRight_def, kron_apply, HMat.id_apply, if_neg hb,
        mul_zero, mul_zero]
    · rw [associator_inv, perm_comp_apply, whiskerRight_def, whiskerLeft_def, kron_apply,
        kron_apply, HMat.id_apply, HMat.id_apply, if_pos rfl, if_pos rfl, one_mul, mul_one]
      rfl

/-- Example. The vector `∑ i, e_i ⊗ F e_i` is an isometric cup with constant `β` exactly when
`Tr (F* F) = 1` and `F F̄ = β`. -/
theorem isIsometricCup_cupVector (F : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    IsIsometricCup (cupVector F) β ↔
      (F.conjTranspose * F).trace = 1 ∧ F * F.map star = (β : ℂ) • 1 := by
  have hunit (i j : Fin n) : ((β : ℂ) • ((ρ_ (⟨Fin n⟩ : HMat)).hom ≫ (λ_ (⟨Fin n⟩ : HMat)).inv))
      (i, PUnit.unit) (PUnit.unit, j) = ((β : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) j i := by
    rw [HMat.smul_apply, rightUnitor_hom, perm_comp_apply, leftUnitor_inv, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    refine congrArg _ ?_
    by_cases hij : i = j
    · exact (if_pos (congrArg (PUnit.unit, ·) hij)).trans (if_pos hij.symm).symm
    · exact (if_neg fun h => hij (congrArg Prod.snd h)).trans (if_neg (Ne.symm hij)).symm
  refine ⟨fun h => ⟨?_, Matrix.ext fun i j => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [← cupVector_comp_dagger]
    exact congrFun₂ h.comp_dagger _ _
  · rw [← cupVector_snake_apply, ← hunit]
    exact congrFun₂ h.snake _ _
  · exact HMat.hom_ext fun ⟨⟩ ⟨⟩ => (cupVector_comp_dagger _).trans h.1
  · exact HMat.hom_ext fun ⟨i, ⟨⟩⟩ ⟨⟨⟩, j⟩ => (cupVector_snake_apply _ i j).trans
      ((congrFun₂ h.2 j i).trans (hunit i j).symm)

/-- Example. For an invertible matrix `F` the vector `∑ i, e_i ⊗ F e_i` is an isometric cup with
constant `β` exactly when `F` is a normalised parameter of a free orthogonal quantum group with
constant `β`. -/
theorem isIsometricCup_iff_isNormalizedParameter (F : GL (Fin n) ℂ) (β : ℝ) :
    IsIsometricCup (cupVector (F : Matrix (Fin n) (Fin n) ℂ)) β ↔ IsNormalizedParameter F β :=
  (isIsometricCup_cupVector _ β).trans and_comm

/-- Value. The symmetric unit vector `(e₁ ⊗ e₁ + e₂ ⊗ e₂) / √2` of the tensor square of `ℂ²` is an
isometric cup with constant `1 / 2`. -/
theorem isIsometricCup_symmetric :
    IsIsometricCup (cupVector !![(√2 : ℂ)⁻¹, 0; 0, (√2 : ℂ)⁻¹]) (1 / 2) := by
  have h : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [isIsometricCup_cupVector]
  constructor
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, h]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h]

/-- Value. The antisymmetric unit vector `(e₁ ⊗ e₂ - e₂ ⊗ e₁) / √2` of the tensor square of `ℂ²` is
an isometric cup with constant `-1 / 2`. -/
theorem isIsometricCup_antisymmetric :
    IsIsometricCup (cupVector !![0, -(√2 : ℂ)⁻¹; (√2 : ℂ)⁻¹, 0]) (-1 / 2) := by
  have h : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [isIsometricCup_cupVector]
  constructor
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, h]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, h]

/-- Value. The unit vector `e₁ ⊗ e₂` of the tensor square of `ℂ²` has the constant `0`: it does not
make `ℂ²` its own conjugate. -/
theorem isIsometricCup_single : IsIsometricCup (cupVector !![0, 0; 1, 0]) 0 := by
  rw [isIsometricCup_cupVector]
  constructor
  · simp [Matrix.trace_fin_two, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Non-example. The vector `e₁ ⊗ e₁ + e₂ ⊗ e₂` of the tensor square of `ℂ²` has the norm `√2`, so
it is not an isometric cup. -/
theorem not_isIsometricCup_one (β : ℝ) :
    ¬ IsIsometricCup (cupVector (1 : Matrix (Fin 2) (Fin 2) ℂ)) β := by
  rw [isIsometricCup_cupVector]
  simp

end Matrices

section GradedLines

open RibbonBalancedSanity

/-- Example. The line of degree `1` graded by `ℤ/2` is its own inverse, by an isometric cup with
constant `1`. -/
theorem isIsometricCup_ofEq_one :
    IsIsometricCup (X := (⟨1⟩ : Ln (ZMod 2))) (ofEq rfl 1) 1 :=
  ⟨RibbonBalancedSanity.hom_ext (by simp), RibbonBalancedSanity.hom_ext (by simp)⟩

/-- Non-example. The constant of that isometric cup is not `-1`. -/
theorem not_isIsometricCup_neg_one :
    ¬ IsIsometricCup (X := (⟨1⟩ : Ln (ZMod 2))) (ofEq rfl 1) (-1) := by
  intro h
  have := congrArg v h.snake
  rw [v_smul] at this
  norm_num at this

/-- Non-example. For the line of degree `1` graded by `ℤ/2`, the morphism with scalar `2` is not an
isometric cup. -/
theorem not_isIsometricCup_ofEq_two (β : ℝ) :
    ¬ IsIsometricCup (X := (⟨1⟩ : Ln (ZMod 2))) (ofEq rfl 2) β := by
  intro h
  have := congrArg v h.comp_dagger
  norm_num at this

end GradedLines

end IsometricCupSanity

end Published.FreeOrthogonal
