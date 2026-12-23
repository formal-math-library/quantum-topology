import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.TensorCat.Modular.Sanity
import Canon.TensorCat.QuantumDimension.Sanity
import Canon.TensorCat.ToricCode.Sanity
import Canon.TensorCat.TotalQuantumDimension
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests of the total quantum dimension

* In a pre-modular category over `ℂ` its square is the dimension of the category, it is at least
  `1`, and it is the square root of the sum of the squared absolute values of the quantum
  dimensions.
* It is `1` for vector spaces, `2` for the toric code and for the three-fermion category, `√2` for
  the semions and for graded lines of which one has dimension `-1`, and `√6` for the
  representations of the symmetries of a triangle, of which one has dimension `2`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat.TotalQuantumDimensionSanity

section General

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The quantum dimensions are real, so each squared absolute value is the square itself and the
dimension is the sum of the squared absolute values. -/
theorem premodularDim_eq_sum_norm_sq (h : IsPremodular ℂ θ) :
    premodularDim ℂ θ = ((∑ᶠ a : SimpleClass C, ‖quantumDimension ℂ θ a.out‖ ^ 2 : ℝ) : ℂ) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, ModularSanity.premodularDim_eq_sum ℂ θ h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨r, hr⟩ := h.exists_real_map_ribbonScalarDim (RingHom.id ℂ) a
  rw [RingHom.id_apply] at hr
  rw [quantumDimension, if_pos h.2, hr, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_pow]

/-- The total quantum dimension is `√(∑ |d_a|²)`, the root of the sum of the squared quantum
dimensions. -/
theorem totalQuantumDimension_eq_sqrt_sum (h : IsPremodular ℂ θ) :
    totalQuantumDimension θ =
      Real.sqrt (∑ᶠ a : SimpleClass C, ‖quantumDimension ℂ θ a.out‖ ^ 2) := by
  rw [totalQuantumDimension, premodularDim_eq_sum_norm_sq h, Complex.ofReal_re]

/-- The square of the total quantum dimension is the dimension of the category: taking the real
part loses nothing. -/
theorem totalQuantumDimension_sq (h : IsPremodular ℂ θ) :
    ((totalQuantumDimension θ : ℂ)) ^ 2 = premodularDim ℂ θ := by
  obtain ⟨r, hr, e⟩ := h.exists_pos_map_premodularDim (RingHom.id ℂ)
  rw [RingHom.id_apply] at e
  rw [totalQuantumDimension, e, Complex.ofReal_re, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]

/-- The total quantum dimension is at least `1`, as the unit object is a sector of dimension
`1`. -/
theorem one_le_totalQuantumDimension (h : IsPremodular ℂ θ) : 1 ≤ totalQuantumDimension θ := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  rw [totalQuantumDimension_eq_sqrt_sum h, finsum_eq_sum_of_fintype, Real.one_le_sqrt]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun a _ => sq_nonneg _)
    (Finset.mem_univ (SimpleClass.unit ℂ C)))
  rw [quantumDimension, if_pos h.2, ribbonScalarDim_unit_out ℂ θ h.2.1]
  simp

/-- Outside pre-modular categories the value is `0`. -/
theorem totalQuantumDimension_of_not_isPremodular (h : ¬ IsPremodular ℂ θ) :
    totalQuantumDimension θ = 0 := by
  rw [totalQuantumDimension, ModularSanity.premodularDim_of_not_isPremodular ℂ θ h]
  simp

end General

/-- Vector spaces: one sector, total quantum dimension `1`. -/
theorem totalQuantumDimension_vec :
    totalQuantumDimension (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 1 := by
  rw [totalQuantumDimension, ModularSanity.premodularDim_vec]
  simp

/-- The toric code: four sectors of dimension `1`, total quantum dimension `2`. -/
theorem totalQuantumDimension_toricCode : totalQuantumDimension ToricCode.twist = 2 := by
  obtain ⟨x, -, -, -, -, -, -, hdim, -⟩ := ToricCodeSanity.toricCode_modular_data
  rw [totalQuantumDimension, hdim]
  rw [show ((4 : ℂ)).re = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- The semions: two sectors, total quantum dimension `√2`. -/
theorem totalQuantumDimension_semion :
    totalQuantumDimension (VecG.twist ModularSanity.semionCocycle) = Real.sqrt 2 := by
  rw [totalQuantumDimension, ModularSanity.premodularDim_semion]
  norm_num

/-- Lines graded by two elements with the ribbon structure in which the odd line has dimension
`-1`: the squares count, and the total quantum dimension is `√2`, not `0`. -/
theorem totalQuantumDimension_negative (ζ : mulAbelianCocycles₃ ℤˣ ℂˣ) :
    totalQuantumDimension (VecG.twist ζ ≪≫ VecG.charAut _ (Units.map (Int.castRingHom ℂ).toMonoidHom))
      = Real.sqrt 2 := by
  rw [totalQuantumDimension, ModularSanity.premodularDim_vecG_charAut ζ _ fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp]
  norm_num

/-- The representations of the symmetries of a triangle: three sectors, of dimensions `1`, `1`
and `2`, total quantum dimension `√6`. -/
theorem totalQuantumDimension_fdRep_dihedralThree :
    totalQuantumDimension (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) = Real.sqrt 6 := by
  have : NeZero (Nat.card (DihedralGroup 3) : ℂ) := ⟨by simp⟩
  rw [totalQuantumDimension, (ModularSanity.premodularDim_fdRep ℂ (DihedralGroup 3)).2]
  rw [DihedralGroup.nat_card]
  norm_num

end TensorCat.TotalQuantumDimensionSanity

end
