import Canon.TensorCat.TopologicalSMatrix
import Canon.Lemmas.TensorCat.TopologicalSMatrix
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricModularData
import Canon.Lemmas.QuantumSl2.IsingDimensions

/-!
# Tests for the topological S-matrix

The topological S-matrix `TensorCat.topologicalSMatrix θ` has the entries
`s_{a b} = D⁻¹ Tr(c_{b^*, a} ∘ c_{a, b^*})` with `D = √(∑ d_c ^ 2)`.

General facts, for a braided fusion category over `ℂ` with a ribbon structure: the sum
`∑ d_c ^ 2` is the square of a positive real number `D`; `s_{a b} = D⁻¹ s_{a, b^*}` for the
S-matrix `(s_{x, y})` without factor and without dual, and `s_{a b} = D⁻¹ s_{b^*, a}` for the
S-matrix of Rowell and Wang; the matrix is symmetric and unchanged under the duality of both
labels; its row of the unit is `s_{1 x} = d_x / D`; `s_{a b} = D⁻¹ ∑_c N_{a b^*}^c d_c θ_c /
(θ_a θ_b)`; `s_{a x} s_{b x} = s_{1 x} ∑_c N_{a b}^c s_{c x}`; and in a modular category the
matrix is unitary.

Examples: the semion category, with the matrix `(1 / √2) (1, 1; 1, -1)`; the toric code, with
the entries `(1 / 2) (-1) ^ (x₁ y₂ + y₁ x₂)`; the graded vector spaces of `ℤ/3` with
`ω = exp (2 π i / 3)`, with the entries `(1 / √3) ω ^ (x y)`, where the dual of the second
label matters: without it the entries would be `(1 / √3) ω ^ (2 x y)`; the quotient category of
quantum `sl₂` at a sixteenth root of unity, with the fusion rules of the Ising category and the
matrix `(1 / 2) (1, √2, 1; √2, 0, -√2; 1, -√2, 1)`, where `D = 2` is not the sum `2 + √2` of
the dimensions.  Super vector spaces are not modular and their matrix `(1 / √2) (1, 1; 1, 1)`
is not unitary.
-/

namespace TensorCat

namespace TopologicalSMatrixSanity

universe v u

open CategoryTheory MonoidalCategory

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- In a braided fusion category over `ℂ` with a ribbon structure, the sum of the squares of the
dimensions of the simple objects is the square of a positive real number: the square root in the
definition is this number. -/
theorem exists_pos_sqrt_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ) :
    ∃ D : ℝ, 0 < D ∧ (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2 ∧
      Real.sqrt (∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2).re = D := by
  obtain ⟨D, hD0, hD⟩ := h.exists_pos_sq_eq_sum
  exact ⟨D, hD0, hD, sqrt_re_sum_ribbonScalarDim_sq θ hD0.le hD⟩

/-- The entry `s_{a b}` is `D⁻¹ s_{b^*, a}`, where `(s_{x^*, y})` is the S-matrix of Rowell and
Wang and `D ≥ 0` is the real number with `D ^ 2 = ∑ d_c ^ 2`. -/
theorem topologicalSMatrix_eq_inv_mul_dualSMatrix (θ : 𝟭 C ≅ 𝟭 C) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b = (D : ℂ)⁻¹ * dualSMatrix ℂ θ b a :=
  TensorCat.topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0 hD a b

/-- In a fusion category the entry `s_{a b}` is `D⁻¹ s_{a, b^*}`, where `(s_{x, y})` is the
S-matrix with the entries `Tr(c_{y, x} ∘ c_{x, y})`, `b^*` is the dual class of `b`, and `D ≥ 0`
is the real number with `D ^ 2 = ∑ d_c ^ 2`. -/
theorem topologicalSMatrix_eq_inv_mul_sMatrix [IsFusion ℂ C] (θ : 𝟭 C ≅ 𝟭 C) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b = (D : ℂ)⁻¹ * sMatrix ℂ θ a (SimpleClass.dual ℂ b) :=
  TensorCat.topologicalSMatrix_eq_inv_mul_sMatrix θ hD0 hD a b

/-- The topological S-matrix of a braided fusion category with a ribbon structure is
symmetric: `s_{a b} = s_{b a}`. -/
theorem topologicalSMatrix_symm [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a b : SimpleClass C) : topologicalSMatrix θ a b = topologicalSMatrix θ b a :=
  h.topologicalSMatrix_symm a b

/-- The topological S-matrix of a braided fusion category with a ribbon structure is unchanged
when both labels are replaced by their duals: `s_{a^* b^*} = s_{a b}`. -/
theorem topologicalSMatrix_dual_dual [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a b : SimpleClass C) :
    topologicalSMatrix θ (SimpleClass.dual ℂ a) (SimpleClass.dual ℂ b) =
      topologicalSMatrix θ a b :=
  h.topologicalSMatrix_dual_dual a b

/-- The row of the unit label: `s_{1 x} = d_x / D`. -/
theorem topologicalSMatrix_unit_left [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (x : SimpleClass C) :
    topologicalSMatrix θ (SimpleClass.unit ℂ C) x = ribbonScalarDim ℂ θ x.out / D :=
  h.topologicalSMatrix_unit_left hD0 hD x

/-- The expansion over the fusion channels:
`s_{a b} = D⁻¹ ∑_c N_{a b^*}^c d_c θ_c / (θ_a θ_b)`. -/
theorem topologicalSMatrix_eq_sum [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b =
      (D : ℂ)⁻¹ * ∑ c : SimpleClass C,
        (fusionCoeff ℂ a.out (SimpleClass.dual ℂ b).out c.out : ℂ) *
          ribbonScalarDim ℂ θ c.out * twistScalar ℂ θ c.out /
            (twistScalar ℂ θ a.out * twistScalar ℂ θ b.out) :=
  h.topologicalSMatrix_eq_sum hD0 hD a b

/-- The columns give characters of the fusion rules:
`s_{a x} s_{b x} = s_{1 x} ∑_c N_{a b}^c s_{c x}`. -/
theorem topologicalSMatrix_mul_topologicalSMatrix [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) (a b x : SimpleClass C) :
    topologicalSMatrix θ a x * topologicalSMatrix θ b x =
      topologicalSMatrix θ (SimpleClass.unit ℂ C) x *
        ∑ c : SimpleClass C,
          (fusionCoeff ℂ a.out b.out c.out : ℂ) * topologicalSMatrix θ c x :=
  h.topologicalSMatrix_mul_topologicalSMatrix a b x

/-- With the factor `1 / D` the topological S-matrix of a modular category is unitary. -/
theorem topologicalSMatrix_mem_unitaryGroup [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) : topologicalSMatrix θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ :=
  h.topologicalSMatrix_mem_unitaryGroup

end General

/-! ### The semion category -/

section Semion

open scoped Classical

attribute [local instance] VecG.fintypeSemionClass

/-- The topological S-matrix of the semion category is `(1 / √2) (1, 1; 1, -1)`: the total
quantum dimension is `√2` and the entry at the pair of semions is negative. -/
theorem topologicalSMatrix_semion (g h : Multiplicative (ZMod 2)) :
    topologicalSMatrix (VecG.twist VecG.semion) (VecG.semionClass g) (VecG.semionClass h) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if g = VecG.genTwo ∧ h = VecG.genTwo then -1 else 1) := by
  have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl
  rw [VecG.topologicalSMatrix_twist_eq, hc, dualSMatrix_apply,
    VecG.endScalar_sPairing_rightDual_semionClass, Nat.cast_ofNat]
  simp only [and_comm]

/-- The semion category is modular and its topological S-matrix is unitary. -/
theorem topologicalSMatrix_semion_mem_unitaryGroup :
    topologicalSMatrix (VecG.twist VecG.semion) ∈ Matrix.unitaryGroup VecG.SemionClass ℂ :=
  VecG.isModular_semion.topologicalSMatrix_mem_unitaryGroup

end Semion

/-! ### The toric code -/

section ToricCode

open scoped Classical

attribute [local instance] VecG.fintypeToricClass

/-- The topological S-matrix of the toric code has the entries
`(1 / 2) (-1) ^ (x₁ y₂ + y₁ x₂)`: the total quantum dimension is `2`. -/
theorem topologicalSMatrix_toricCode (x y : ZMod 2 × ZMod 2) :
    topologicalSMatrix (VecG.twist ToricCode.cocycle) (VecG.toricClass x) (VecG.toricClass y) =
      (2 : ℂ)⁻¹ * (if x.1 * y.2 + y.1 * x.2 = 0 then 1 else -1) := by
  have hc : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := rfl
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [VecG.topologicalSMatrix_twist_eq, hc, h4, VecG.dualSMatrix_toricCode, add_comm,
    Complex.ofReal_ofNat]

end ToricCode

/-! ### Graded vector spaces of `ℤ/3` over the complex numbers -/

section CyclicThree

open scoped Classical

attribute [local instance] VecG.fintypeClassThreeComplex

/-- The topological S-matrix of the graded vector spaces of `ℤ/3` with the braiding
`ω ^ (x y)`, `ω = exp (2 π i / 3)`, has the entries `(1 / √3) ω ^ (x y)`. -/
theorem topologicalSMatrix_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    topologicalSMatrix (VecG.twist VecG.cyclicThreeComplex) (VecG.classThreeComplex g)
        (VecG.classThreeComplex h) =
      ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (VecG.cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val) := by
  have hc : Fintype.card (Multiplicative (ZMod 3)) = 3 := rfl
  rw [VecG.topologicalSMatrix_twist_eq, hc, VecG.dualSMatrix_cyclicThreeComplex,
    mul_comm h.toAdd.val, Nat.cast_ofNat]

/-- The dual of the second label matters: at the class of degree `1`, which is not its own
dual, the entry `(1 / √3) ω` is not `1 / √3` times the entry `ω ^ 2` of the S-matrix
`(s_{x, y})` without the dual. -/
theorem topologicalSMatrix_cyclicThreeComplex_ne :
    topologicalSMatrix (VecG.twist VecG.cyclicThreeComplex)
        (VecG.classThreeComplex (Multiplicative.ofAdd 1))
        (VecG.classThreeComplex (Multiplicative.ofAdd 1)) ≠
      ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * sMatrix ℂ (VecG.twist VecG.cyclicThreeComplex)
        (VecG.classThreeComplex (Multiplicative.ofAdd 1))
        (VecG.classThreeComplex (Multiplicative.ofAdd 1)) := by
  rw [topologicalSMatrix_cyclicThreeComplex, VecG.sMatrix_cyclicThreeComplex]
  intro h
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num)))
  have h' := mul_left_cancel₀ h3 h
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    VecG.cubeRootUnit_pow_eq_pow_iff] at h'
  revert h'
  decide

end CyclicThree

/-! ### Super vector spaces -/

section Fermion

open scoped Classical

attribute [local instance] VecG.fintypeFermionClass

/-- All entries of the topological S-matrix of super vector spaces are `1 / √2`. -/
theorem topologicalSMatrix_fermion (a b : VecG.FermionClass) :
    topologicalSMatrix (VecG.twist VecG.fermion) a b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl
  rw [VecG.topologicalSMatrix_twist_eq, hc, dualSMatrix_apply,
    VecG.endScalar_sPairing_rightDual_fermion, mul_one, Nat.cast_ofNat]

/-- Super vector spaces are not modular, and their topological S-matrix is not unitary: its
two rows are equal. -/
theorem topologicalSMatrix_fermion_not_mem_unitaryGroup :
    ¬ IsModular ℂ (VecG.twist VecG.fermion) ∧
      topologicalSMatrix (VecG.twist VecG.fermion) ∉ Matrix.unitaryGroup VecG.FermionClass ℂ := by
  refine ⟨VecG.not_isModular_fermion, fun h => ?_⟩
  have hdet := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.1 h)
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_zero_of_row_eq VecG.simpleClassEquiv_fermion_one_ne_genTwo, zero_mul] at hdet
  · exact zero_ne_one hdet
  · funext c
    rw [topologicalSMatrix_fermion, topologicalSMatrix_fermion]

end Fermion

/-! ### Quantum `sl₂` at a sixteenth root of unity: the Ising fusion rules -/

section QuantumSl2

open scoped Classical

/-- The topological S-matrix of the quotient category of quantum `sl₂` at
`s = exp (2 π i / 16)`, a modular category with the fusion rules of the Ising category: in the
order of the unit object, the fundamental object and the third simple object it is
`(1 / 2) (1, √2, 1; √2, 0, -√2; 1, -√2, 1)`.  The total quantum dimension is `2`, while the
dimensions `1, √2, 1` have the sum `2 + √2`. -/
theorem topologicalSMatrix_quantumSl2_complex {s : ℂˣ}
    [Fintype (SimpleClass (QuantumSl2.FundamentalQuotient s))]
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    ∃ e : Fin 3 ≃ SimpleClass (QuantumSl2.FundamentalQuotient s),
      Nonempty ((e 0).out ≅ 𝟙_ (QuantumSl2.FundamentalQuotient s)) ∧
      Nonempty ((e 1).out ≅ QuantumSl2.FundamentalQuotient.fundamental s) ∧
      ∀ i j, topologicalSMatrix (QuantumSl2.FundamentalQuotient.twist s) (e i) (e j) =
        (2 : ℂ)⁻¹ * !![1, (Real.sqrt 2 : ℂ), 1;
          (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ);
          1, -(Real.sqrt 2 : ℂ), 1] i j := by
  have h4 := QuantumSl2.FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  obtain ⟨e, h0, h1, -, hS⟩ :=
    QuantumSl2.FundamentalQuotient.exists_simpleClass_equiv_ribbonScalarDim_of_four h4
  rw [QuantumSl2.FundamentalQuotient.sq_add_inv_sq_of_eq_exp_sixteenth hs] at hS
  refine ⟨e, h0, h1, fun i j => ?_⟩
  rw [QuantumSl2.FundamentalQuotient.topologicalSMatrix_eq_of_eq_exp_sixteenth hs,
    dualSMatrix_apply, hS]
  fin_cases i <;> fin_cases j <;> rfl

/-- In the same category the entry of the topological S-matrix at the class of the unit object
is `1 / D = 1 / 2`. -/
theorem topologicalSMatrix_quantumSl2_unit {s : ℂˣ}
    [Fintype (SimpleClass (QuantumSl2.FundamentalQuotient s))]
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (a : SimpleClass (QuantumSl2.FundamentalQuotient s))
    (ha : Nonempty (a.out ≅ 𝟙_ (QuantumSl2.FundamentalQuotient s))) :
    topologicalSMatrix (QuantumSl2.FundamentalQuotient.twist s) a a = (2 : ℂ)⁻¹ := by
  obtain ⟨e, h0, -, h⟩ := topologicalSMatrix_quantumSl2_complex hs
  have hae : a = e 0 := by
    obtain ⟨ι⟩ := ha
    obtain ⟨ι0⟩ := h0
    rw [← SimpleClass.mk_out a, ← SimpleClass.mk_out (e 0)]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨ι ≪≫ ι0.symm⟩
  rw [hae, h]
  simp

end QuantumSl2

end TopologicalSMatrixSanity

end TensorCat
