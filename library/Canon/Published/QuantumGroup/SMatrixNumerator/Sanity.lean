import Canon.Published.QuantumGroup.SMatrixNumerator
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.WeylDenominator
import Canon.Lemmas.Verlinde.RankOneCharacter
import Mathlib

/-!
# Tests for the numerator of the S-matrix of a quantum group

* The sum is alternating in each of its two weights and symmetric, as the `S`-matrix is, and it
  vanishes on the walls.
* It is the value of the Weyl alternant of one weight at the character given by the other.
* At the Weyl vector it is the product of the quantum Weyl formula: the first row of the
  `S`-matrix is the row of the quantum dimensions.
* For `sl₂` the entries of the `S`-matrix are the quantum integers `[(a + 1) (b + 1)]`; in type
  `A` the sum runs over the permutations of the coordinates.
-/

namespace Published.QuantumGroup.SMatrixNumeratorSanity

open _root_.QuantumGroup CartanDatum

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)

/-- The sum is symmetric in the two weights. -/
theorem sMatrixNumerator_comm (x y : I → ℤ) :
    sMatrixNumerator C s x y = sMatrixNumerator C s y x := by
  rw [sMatrixNumerator, sMatrixNumerator, ← finsum_comp_equiv (Equiv.inv C.weylGroup)]
  refine finsum_congr fun w => ?_
  have h : C.scaledWeightForm x (((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) =
      C.scaledWeightForm y ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) := by
    rw [← C.scaledWeightForm_apply_apply w.2, C.scaledWeightForm_comm, Subgroup.coe_inv]
    congr 1
    exact (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).apply_symm_apply y
  rw [Equiv.inv_apply, h, Subgroup.coe_inv, map_inv]
  rcases Int.units_eq_one_or (LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) with h | h <;>
    rw [h] <;> simp

/-- The sum is alternating: moving a weight by an element of the Weyl group multiplies it by the
sign of that element. -/
theorem sMatrixNumerator_apply (u : C.weylGroup) (x y : I → ℤ) :
    sMatrixNumerator C s x ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) =
      ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * sMatrixNumerator C s x y := by
  rw [sMatrixNumerator, sMatrixNumerator, ← smul_eq_mul, smul_finsum]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.mulRight u)]
  refine finsum_congr fun w => ?_
  rw [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, smul_eq_mul]
  rcases Int.units_eq_one_or (LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) with h | h <;>
    rw [h] <;> simp

/-- The character `z ↦ 2 D (x, z)` of the weight lattice. -/
def twoForm (x : I → ℤ) : (I → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun z => 2 * C.scaledWeightForm x z) fun z z' => by
    rw [C.scaledWeightForm_add_right, mul_add]

/-- The sum is the value of the Weyl alternant of `y` at the character `z ↦ q ^ (2 (x, z))`. -/
theorem sMatrixNumerator_eq_expEval (hC : C.IsFiniteType) (x y : I → ℤ) :
    sMatrixNumerator C s x y = expEval s (twoForm C x) (C.weylAlternant y) := by
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  rw [expEval_weylAlternant, sMatrixNumerator, finsum_eq_sum_of_fintype]
  rfl

/-- The sum vanishes on the walls: it is `0` at a weight with a coordinate `0`. -/
theorem sMatrixNumerator_eq_zero (hC : C.IsFiniteType) (x : I → ℤ) {y : I → ℤ} {i : I}
    (h : y i = 0) : sMatrixNumerator C s x y = 0 := by
  rw [sMatrixNumerator_eq_expEval C s hC, C.weylAlternant_eq_zero_of_apply_eq_zero h, map_zero]

/-- For an infinite Weyl group the value is `0`. -/
theorem sMatrixNumerator_eq_zero_of_infinite [Infinite C.weylGroup] (x y : I → ℤ) :
    sMatrixNumerator C s x y = 0 := by
  refine finsum_of_infinite_support (Set.infinite_univ.mono fun w _ => ?_)
  rw [Function.mem_support]
  rcases Int.units_eq_one_or (LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) with h | h <;>
    rw [h] <;> simpa using zpow_ne_zero _ s.ne_zero

/-- The pairing of a weight with twice the Weyl vector is the sum of the pairings with the
positive roots. -/
theorem two_mul_scaledWeightForm_rho (hC : C.IsFiniteType) (x : I → ℤ) :
    2 * C.scaledWeightForm x C.rho =
      ∑ β ∈ hC.finite_positiveRoots.toFinset, C.index * C.form β x := by
  have h : C.toWeight (∑ β ∈ hC.finite_positiveRoots.toFinset, β) = 2 • C.rho := by
    rw [← hC.toWeight_twoRho, twoRho, finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots]
    rfl
  have h2 := C.scaledWeightForm_toWeight_left (∑ β ∈ hC.finite_positiveRoots.toFinset, β) x
  rw [h, C.scaledWeightForm_comm, ← natCast_zsmul, C.scaledWeightForm_smul_right] at h2
  rw [← Finset.mul_sum]
  refine h2.trans (congrArg _ ?_)
  simp only [form, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The first row of the S-matrix.** At the Weyl vector the sum is the product of the factors
`q ^ (β, x) - q ^ (-(β, x))` over the positive roots `β`, so that the quotient of its values at
`x = λ + ρ` and `x = ρ` is the quantum dimension of the simple module of highest weight `λ`. -/
theorem sMatrixNumerator_rho (hC : C.IsFiniteType) (x : I → ℤ) :
    sMatrixNumerator C s x C.rho = ∏ β ∈ hC.finite_positiveRoots.toFinset,
      ((((s ^ C.index) ^ C.form β x : Kˣ) : K) - (((s ^ C.index) ^ (-C.form β x) : Kˣ) : K)) := by
  have h (β : I → ℤ) : expEval s (twoForm C x) (1 - AddMonoidAlgebra.single (-C.toWeight β) 1) =
      1 - ((s ^ (-(2 * (C.index * C.form β x))) : Kˣ) : K) := by
    rw [map_sub, map_one, expEval_single, Int.cast_one, one_mul, map_neg]
    congr 4
    rw [← C.scaledWeightForm_toWeight_left, C.scaledWeightForm_comm]
    rfl
  have hρ : expEval s (twoForm C x) (AddMonoidAlgebra.single C.rho 1) =
      ∏ β ∈ hC.finite_positiveRoots.toFinset, ((s ^ (C.index * C.form β x) : Kˣ) : K) := by
    rw [expEval_single, Int.cast_one, one_mul, ← Units.coe_prod]
    congr 1
    rw [show twoForm C x C.rho = 2 * C.scaledWeightForm x C.rho from rfl,
      two_mul_scaledWeightForm_rho C hC]
    exact map_sum (zpowersHom Kˣ s).toAdditive _ _
  rw [sMatrixNumerator_eq_expEval C s hC, hC.weylAlternant_rho_eq_prod, map_mul, map_prod, hρ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [h, mul_sub, mul_one, ← Units.val_mul, ← zpow_add, ← zpow_mul, ← zpow_mul]
  congr 3
  ring

end General

section Values

variable {K : Type*} [Field K] (s : Kˣ)

/-- For `sl₂`, where `q = s ^ 2`, the sum at the weights `a` and `b` is `q ^ (a b) - q ^ (-a b)`. -/
theorem sMatrixNumerator_typeA_one (x y : Fin 1 → ℤ) :
    sMatrixNumerator (typeA 1) s x y =
      (((s ^ 2) ^ (x 0 * y 0) : Kˣ) : K) - (((s ^ 2) ^ (-(x 0 * y 0)) : Kˣ) : K) := by
  have h (n : ℤ) : s ^ (2 * n) = (s ^ 2) ^ n := by rw [zpow_mul, zpow_ofNat]
  rw [sMatrixNumerator_eq_expEval _ s (isFiniteType_typeA 1),
    Verlinde.weylAlternant_eq_sub_of_unique, map_sub, expEval_single, expEval_single, map_neg,
    Int.cast_one, one_mul, one_mul,
    show twoForm (typeA 1) x y = 2 * (typeA 1).scaledWeightForm x y from rfl,
    Verlinde.TypeA1.scaledWeightForm_eq, ← mul_neg, h, h]

/-- For `sl₂` and `s = 2`, so `q = 4`, the sum at the weights `1` and `1` is `4 - 1 / 4`. -/
theorem sMatrixNumerator_typeA_one_two :
    sMatrixNumerator (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) (fun _ => 1) =
      15 / 4 := by
  rw [sMatrixNumerator_typeA_one]
  norm_num

/-- **The S-matrix of `sl₂`.** Its entry at the weights `a` and `b` is the quantum integer
`[(a + 1) (b + 1)]`, here for `a = 1` and `b = 2`: it is `[6] = q⁵ + q³ + q + q⁻¹ + q⁻³ + q⁻⁵`. -/
theorem sl2_entry_one_two (hq : ((s ^ 2 : Kˣ) : K) ≠ (((s ^ 2)⁻¹ : Kˣ) : K)) :
    sMatrixNumerator (typeA 1) s (fun _ => 1 + 1) (fun _ => 2 + 1) /
        sMatrixNumerator (typeA 1) s (typeA 1).rho (typeA 1).rho =
      (s ^ 2 : K) ^ 5 + (s ^ 2 : K) ^ 3 + (s ^ 2 : K) + ((s ^ 2 : K)⁻¹ + (s ^ 2 : K)⁻¹ ^ 3 +
        (s ^ 2 : K)⁻¹ ^ 5) := by
  rw [sMatrixNumerator_typeA_one, sMatrixNumerator_typeA_one, div_eq_iff]
  · simp only [rho, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
    have hs : (s : K) ≠ 0 := s.ne_zero
    norm_num
    field_simp
    ring
  · simpa [rho, sub_eq_zero] using hq

/-- **Type `A`.** For `sl_(n + 1)` a weight is given by its coordinates up to a common constant, and
the sum runs over the permutations of the coordinates. -/
theorem sMatrixNumerator_typeAWeight {n : ℕ} (g : Fin (n + 1) → ℤ) {f : Fin (n + 1) → ℤ}
    (hf : StrictAnti f) :
    sMatrixNumerator (typeA n) s (typeAWeight n g) (typeAWeight n f) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((s ^ (2 * ((n + 1) * ∑ j, g j * f (σ j) - (∑ j, g j) * ∑ j, f j)) : Kˣ) : K) := by
  rw [sMatrixNumerator_eq_expEval _ s (isFiniteType_typeA n), weylAlternant_typeAWeight hf,
    typeAAlternant, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [expEval_single, show twoForm (typeA n) (typeAWeight n g) (typeAWeight n (f ∘ σ)) =
    2 * (typeA n).scaledWeightForm (typeAWeight n g) (typeAWeight n (f ∘ σ)) from rfl,
    scaledWeightForm_typeAWeight]
  simp only [Function.comp_apply, Equiv.sum_comp σ f]

end Values

end Published.QuantumGroup.SMatrixNumeratorSanity
