import Canon.Lemmas.ComplementaryLemmas.HeisenbergDouble.Centre
import Canon.Skein.Stated.Groupoid.Sanity
import Canon.Skein.Stated.PoissonLie
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FieldSimp

noncomputable section

open Finset
open scoped Kronecker MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

/-- In the source's convention `E` lowers: `E v₊ = v₋` (fails if `E` is taken upper triangular).
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoE_mulVec_vPlus :
    (slTwoE ℚ).1.mulVec (Pi.single 0 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, slTwoE, Fin.zero_eta, Fin.isValue,
                           Matrix.of_apply, Matrix.cons_val',
                           Matrix.cons_val_fin_one, Matrix.cons_val_zero,
                           Fin.sum_univ_two, Pi.single_eq_same, mul_one,
                           Matrix.cons_val_one, ne_eq, one_ne_zero,
                           not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
                           add_zero, zero_ne_one, Fin.mk_one]

/-- `F v₋ = v₊`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoF_mulVec_vMinus :
    (slTwoF ℚ).1.mulVec (Pi.single 1 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, slTwoF, Fin.zero_eta, Fin.isValue,
                           Matrix.of_apply, Matrix.cons_val',
                           Matrix.cons_val_fin_one, Matrix.cons_val_zero,
                           Fin.sum_univ_two, ne_eq, zero_ne_one,
                           not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
                           Matrix.cons_val_one, Pi.single_eq_same, mul_one,
                           zero_add, Fin.mk_one, add_zero, one_ne_zero]

/-- The `E ⊗ F` entry of `r₊` on `V ⊗ V`: `⟨v₋ ⊗ v₊, r₊ (v₊ ⊗ v₋)⟩ = 2`.
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRPlus_ef :
    tensorToMatrix ℚ (classicalRPlus ℚ) (1, 0) (0, 1) = 2 := by
  simp only [tensorToMatrix, classicalRPlus, invOf_eq_inv, slTwoH, slTwoE, slTwoF, Fin.isValue,
    map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, smul_eq_mul,
    mul_one, zero_add]

/-- The `H ⊗ H` entry of `r₊`: `⟨v₊ ⊗ v₊, r₊ (v₊ ⊗ v₊)⟩ = ½`.
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRPlus_hh :
    tensorToMatrix ℚ (classicalRPlus ℚ) (0, 0) (0, 0) = 2⁻¹ := by
  simp only [tensorToMatrix, classicalRPlus, invOf_eq_inv, slTwoH, slTwoE, slTwoF, Fin.isValue,
    map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_one, smul_eq_mul, mul_zero, add_zero]

/-- `r₋` has its `F ⊗ E` entry where `r₊` has none: `⟨v₊ ⊗ v₋, r₋ (v₋ ⊗ v₊)⟩ = 2`.
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRMinus_fe :
    tensorToMatrix ℚ (classicalRMinus ℚ) (0, 1) (1, 0) = 2 := by
  simp only [tensorToMatrix, classicalRMinus, invOf_eq_inv, slTwoH, slTwoF, slTwoE, Fin.isValue,
    map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_zero, smul_eq_mul,
    mul_one, zero_add]

/-- `E` is Mathlib's elementary matrix `single 1 0 1`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoE_eq_single (R : Type*) [CommRing R] :
    slTwoE R = single (1 : Fin 2) 0 (by decide) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [slTwoE, Fin.zero_eta, Fin.isValue,
                                             Matrix.of_apply,
                                             Matrix.cons_val',
                                             Matrix.cons_val_zero,
                                             Matrix.cons_val_fin_one,
                                             val_single,
                                             Matrix.single,
                                             one_ne_zero,
                                             and_true,
                                             ↓reduceIte,
                                             Fin.mk_one,
                                             Matrix.cons_val_one,
                                             zero_ne_one,
                                             and_self,
                                             and_false]

/-- `F` is Mathlib's elementary matrix `single 0 1 1`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoF_eq_single (R : Type*) [CommRing R] :
    slTwoF R = single (0 : Fin 2) 1 (by decide) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [slTwoF, Fin.zero_eta, Fin.isValue,
                                             Matrix.of_apply,
                                             Matrix.cons_val',
                                             Matrix.cons_val_zero,
                                             Matrix.cons_val_fin_one,
                                             val_single,
                                             Matrix.single,
                                             one_ne_zero,
                                             and_false,
                                             ↓reduceIte,
                                             Fin.mk_one,
                                             Matrix.cons_val_one,
                                             and_self,
                                             zero_ne_one,
                                             and_true]

/-- `H` is Mathlib's `singleSubSingle 0 1 1`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoH_eq_singleSubSingle (R : Type*) [CommRing R] :
    slTwoH R = singleSubSingle (0 : Fin 2) 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [slTwoH, Fin.zero_eta, Fin.isValue,
                                             Matrix.of_apply,
                                             Matrix.cons_val',
                                             Matrix.cons_val_zero,
                                             Matrix.cons_val_fin_one,
                                             val_singleSubSingle,
                                             Matrix.single,
                                             Matrix.sub_apply,
                                             and_self,
                                             ↓reduceIte,
                                             one_ne_zero,
                                             sub_zero,
                                             Fin.mk_one,
                                             Matrix.cons_val_one,
                                             zero_ne_one,
                                             and_false,
                                             and_true,
                                             sub_self,
                                             zero_sub]

end LieAlgebra.SpecialLinear

namespace Matrix.SpecialLinearGroup

/-- `1 ∈ SL₂⁰(2)`.
Catalogue: qt-def-symplectic-core. -/
theorem one_mem_symplecticCore : (1 : SL(2, ℚ)) ∈ symplecticCore ℚ 2 := by
  constructor <;> simp only [bruhatBigCell, Fin.isValue, ne_eq, Set.mem_ofPred_eq, coe_one,
                    one_apply_eq, one_ne_zero, not_false_eq_true, trace_one,
                    Fintype.card_fin, Nat.cast_ofNat]

/-- `[[0, -1], [1, c]]` has trace `c` but lies in `SL₂¹`, so it is in no symplectic core.
Catalogue: qt-def-symplectic-core. -/
theorem not_mem_symplecticCore (c : ℚ) :
    (⟨!![0, -1; 1, c], by simp only [det_fin_two_of, zero_mul, mul_one, sub_neg_eq_add, zero_add]⟩
        : SL(2, ℚ)) ∉ symplecticCore ℚ c := by
  intro h; exact h.1 (by simp)

/-- `-1 ∈ SL₂⁰(-2)` (fails for a core defined by `−tr`, or by `det`).
Catalogue: qt-def-symplectic-core. -/
theorem neg_one_mem_symplecticCore : (-1 : SL(2, ℚ)) ∈ symplecticCore ℚ (-2) := by
  constructor <;> simp only [bruhatBigCell, Fin.isValue, ne_eq, Set.mem_ofPred_eq, coe_neg, coe_one,
                    neg_apply, one_apply_eq, neg_eq_zero, one_ne_zero,
                    not_false_eq_true, trace_neg, trace_one, Fintype.card_fin,
                    Nat.cast_ofNat]

section Brackets

open LieAlgebra.SpecialLinear MvPolynomial

variable (R : Type) [CommRing R] [Invertible (2 : R)]

/-- `r₊` acting on `V ⊗ V`.
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRPlus_eq : tensorToMatrix R (classicalRPlus R) =
    Matrix.of fun ik jl =>
      if ik = jl then (if ik.1 = ik.2 then ⅟2 else -⅟2)
      else if ik = (1, 0) ∧ jl = (0, 1) then 2 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [tensorToMatrix, classicalRPlus, slTwoH, slTwoE, slTwoF, Fin.zero_eta, Fin.isValue,
      map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_apply, smul_apply,
      kroneckerMap_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      smul_eq_mul, mul_zero, add_zero, ↓reduceIte, Fin.mk_one, cons_val_one, Prod.mk.injEq,
      zero_ne_one, and_false, and_true, one_ne_zero, and_self, mul_neg, neg_zero, zero_add,
      neg_neg]

/-- `r₋` acting on `V ⊗ V`.
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRMinus_eq : tensorToMatrix R (classicalRMinus R) =
    Matrix.of fun ik jl =>
      if ik = jl then (if ik.1 = ik.2 then ⅟2 else -⅟2)
      else if ik = (0, 1) ∧ jl = (1, 0) then 2 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [tensorToMatrix, classicalRMinus, slTwoH, slTwoF, slTwoE, Fin.zero_eta, Fin.isValue,
      map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_apply, smul_apply,
      kroneckerMap_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      smul_eq_mul, mul_zero, add_zero, ↓reduceIte, Fin.mk_one, cons_val_one, Prod.mk.injEq,
      zero_ne_one, and_false, one_ne_zero, and_self, and_true, mul_neg, zero_add, neg_zero,
      neg_neg]

omit [Invertible (2 : R)] in
/-- `C 2 = 2` in `MvPolynomial σ R` (helper for the bracket computations below). -/
theorem C_two' {σ : Type} : (C 2 : MvPolynomial σ R) = 2 := map_ofNat C 2

/-- `C ⅟2 * 2 = 1` in `MvPolynomial σ R` (helper for the bracket computations below). -/
theorem C_invOf_two_mul {σ : Type} : (C ⅟2 : MvPolynomial σ R) * 2 = 1 := by
  rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]

/-- `SL₂^D`: `{a, b} = −ab`, `{a, c} = −ac`, `{d, b} = db`, `{d, c} = dc`
(`a, b, c, d = x_{++}, x_{+-}, x_{-+}, x_{--}`).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_generators :
    drinfeldBracket R (X ((), 0, 0)) (X ((), 0, 1)) = -(X ((), 0, 0) * X ((), 0, 1)) ∧
    drinfeldBracket R (X ((), 0, 0)) (X ((), 1, 0)) = -(X ((), 0, 0) * X ((), 1, 0)) ∧
    drinfeldBracket R (X ((), 1, 1)) (X ((), 0, 1)) = X ((), 1, 1) * X ((), 0, 1) ∧
    drinfeldBracket R (X ((), 1, 1)) (X ((), 1, 0)) = X ((), 1, 1) * X ((), 1, 0) := by
  have h := C_invOf_two_mul R (σ := Unit × Fin 2 × Fin 2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [drinfeldBracket, bivectorBracket, sklyaninBivector, Std.le_refl, ↓reduceIte,
      tensorToMatrix_classicalRPlus_eq, Fin.isValue, coordMatrix, sub_apply, mul_apply,
      map_apply, of_apply, Prod.mk.injEq, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, zero_ne_one, and_false, and_true, one_ne_zero, false_and, true_and,
      univ_unique, PUnit.default_eq_unit, C_0, mul_zero, add_zero, zero_add, zero_mul,
      sum_singleton, C_neg, mul_neg, C_two', sub_neg_eq_add, neg_mul, LinearMap.mk₂_apply,
      pderiv_X, Pi.single_eq_same, mul_one, ne_eq, not_false_eq_true, Pi.single_eq_of_ne,
      and_self]
    first
      | linear_combination (X ((), 0, 0) * X ((), 0, 1)) * h
      | linear_combination (X ((), 0, 0) * X ((), 1, 0)) * h
      | linear_combination (X ((), 1, 1) * X ((), 0, 1)) * h
      | linear_combination (X ((), 1, 1) * X ((), 1, 0)) * h
      | linear_combination (-(X ((), 0, 0) * X ((), 1, 0))) * h
      | linear_combination (-(X ((), 0, 1) * X ((), 1, 1))) * h

/-- `SL₂^D`: `{b, c} = 0` and `{a, d} = −2bc`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_bc_ad :
    drinfeldBracket R (X ((), 0, 1)) (X ((), 1, 0)) = 0 ∧
    drinfeldBracket R (X ((), 0, 0)) (X ((), 1, 1)) = -2 * X ((), 0, 1) * X ((), 1, 0) := by
  constructor <;>
  simp only [drinfeldBracket, bivectorBracket, sklyaninBivector, Std.le_refl, ↓reduceIte,
    tensorToMatrix_classicalRPlus_eq, Fin.isValue, coordMatrix, sub_apply, mul_apply, map_apply,
    of_apply, Prod.mk.injEq, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    zero_ne_one, and_false, and_true, one_ne_zero, false_and, true_and, univ_unique,
    PUnit.default_eq_unit, C_0, mul_zero, add_zero, zero_add, zero_mul, sum_singleton, C_neg,
    mul_neg, C_two', sub_neg_eq_add, neg_mul, LinearMap.mk₂_apply, pderiv_X, ne_eq,
    not_false_eq_true, Pi.single_eq_of_ne, and_self, Pi.single_eq_same, mul_one] <;> ring

/-- `det N` is a Casimir of `drinfeldBracket`: `{det N, f} = 0` for every `f ∈ O[Mat₂]`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_det (f : MvPolynomial (Unit × Fin 2 × Fin 2) R) :
    drinfeldBracket R (coordMatrix Unit R ()).det f = 0 := by
  refine bivectorBracket_eq_zero_of_X_right (fun y => ?_) f
  have h := (Aux.drinfeldBracket_det_sub_one R y).1
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero,
    show drinfeldBracket R 1 (X y) = 0 by simp only [drinfeldBracket, bivectorBracket,
                                            LinearMap.mk₂_apply,
                                            Derivation.map_one_eq_zero,
                                            mul_zero,
                                            pderiv_X,
                                            zero_mul,
                                            sum_const_zero]] at h

/-- On `O[SL₂]` the descended bracket is computed on representatives: `{ā, b̄} = −ab`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracketSL_mk :
    drinfeldBracketSL R (Ideal.Quotient.mk _ (X ((), 0, 0))) (Ideal.Quotient.mk _ (X ((), 0, 1))) =
      -Ideal.Quotient.mk _ (X ((), 0, 0) * X ((), 0, 1)) := by
  show Ideal.Quotient.mk _ (drinfeldBracket R (X ((), 0, 0)) (X ((), 0, 1))) = _
  rw [(drinfeldBracket_generators R).1, map_neg]
  rfl

/-- `SL₂^STS`: `{c, d} = 2ac`, `{d, b} = 2ab`, `{b, a} = 2ab`, `{a, c} = 2ac`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_generators :
    stsBracket R (X ((), 1, 0)) (X ((), 1, 1)) = 2 * X ((), 0, 0) * X ((), 1, 0) ∧
    stsBracket R (X ((), 1, 1)) (X ((), 0, 1)) = 2 * X ((), 0, 0) * X ((), 0, 1) ∧
    stsBracket R (X ((), 0, 1)) (X ((), 0, 0)) = 2 * X ((), 0, 0) * X ((), 0, 1) ∧
    stsBracket R (X ((), 0, 0)) (X ((), 1, 0)) = 2 * X ((), 0, 0) * X ((), 1, 0) := by
  have h := C_invOf_two_mul R (σ := Unit × Fin 2 × Fin 2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [stsBracket, bivectorBracket, stsBivector, coordMatrix,
      tensorToMatrix_classicalRPlus_eq, Fin.isValue, tensorToMatrix_classicalRMinus_eq,
      sub_apply, add_apply, mul_apply, kroneckerMap_apply, one_apply, of_apply, ite_mul,
      one_mul, zero_mul, map_apply, Fintype.sum_prod_type, Prod.mk.injEq, sum_ite_irrel,
      Fin.sum_univ_two, and_true, one_ne_zero, and_false, false_and, ↓reduceIte, sum_const_zero,
      sum_ite_eq, mem_univ, mul_ite, mul_one, mul_zero, sum_ite_eq', true_and, zero_ne_one,
      univ_unique, PUnit.default_eq_unit, C_0, add_zero, zero_add, sum_singleton, C_neg,
      mul_neg, C_two', neg_mul, sub_neg_eq_add, LinearMap.mk₂_apply, pderiv_X, ne_eq,
      not_false_eq_true, Pi.single_eq_of_ne, and_self, Pi.single_eq_same]
    first
      | ring1
      | linear_combination (2 * X ((), 1, 0) * X ((), 1, 1)) * h
      | linear_combination (2 * X ((), 1, 1) * X ((), 0, 1)) * h
      | linear_combination (2 * X ((), 0, 1) * X ((), 0, 0)) * h
      | linear_combination (2 * X ((), 0, 0) * X ((), 1, 0)) * h
      | linear_combination (-2 * X ((), 1, 1) * X ((), 0, 1)) * h
      | linear_combination (-2 * X ((), 0, 1) * X ((), 0, 0)) * h
      | linear_combination (-2 * X ((), 1, 0) * X ((), 1, 1)) * h
      | linear_combination (-2 * X ((), 0, 0) * X ((), 1, 0)) * h

/-- `SL₂^STS`: `{d, a} = 0` and `{c, b} = 2a(a − d)` (the source's listed brackets, not their
negatives).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_da_cb :
    stsBracket R (X ((), 1, 1)) (X ((), 0, 0)) = 0 ∧
    stsBracket R (X ((), 1, 0)) (X ((), 0, 1)) =
      2 * X ((), 0, 0) * (X ((), 0, 0) - X ((), 1, 1)) := by
  constructor <;>
  simp only [stsBracket, bivectorBracket, stsBivector, coordMatrix,
    tensorToMatrix_classicalRPlus_eq, Fin.isValue, tensorToMatrix_classicalRMinus_eq, sub_apply,
    add_apply, mul_apply, kroneckerMap_apply, one_apply, of_apply, ite_mul, one_mul, zero_mul,
    map_apply, Fintype.sum_prod_type, Prod.mk.injEq, sum_ite_irrel, Fin.sum_univ_two, and_true,
    one_ne_zero, and_false, false_and, ↓reduceIte, sum_const_zero, sum_ite_eq, mem_univ, mul_ite,
    mul_one, mul_zero, sum_ite_eq', true_and, zero_ne_one, univ_unique, PUnit.default_eq_unit,
    C_0, add_zero, zero_add, sum_singleton, C_neg, mul_neg, C_two', neg_mul, sub_neg_eq_add,
    LinearMap.mk₂_apply, pderiv_X, ne_eq, and_self, not_false_eq_true, Pi.single_eq_of_ne,
    Pi.single_eq_same] <;> ring

/-- `det N` is a Casimir of `stsBracket`: `{det N, f} = 0` for every `f ∈ O[Mat₂]`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_det (f : MvPolynomial (Unit × Fin 2 × Fin 2) R) :
    stsBracket R (coordMatrix Unit R ()).det f = 0 := by
  refine bivectorBracket_eq_zero_of_X_right (fun y => ?_) f
  have h := (Aux.stsBracket_det_sub_one R y).1
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero,
    show stsBracket R 1 (X y) = 0 by simp only [stsBracket, bivectorBracket, LinearMap.mk₂_apply,
                                       Derivation.map_one_eq_zero,
                                       mul_zero, pderiv_X,
                                       zero_mul,
                                       sum_const_zero]] at h

/-- `SL₂^STS` is not `SL₂^D`: `{c, b}_STS = 2a(a − d)` while `{c, b}_D = 0`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_ne_drinfeldBracket [Nontrivial R] : stsBracket R ≠ drinfeldBracket R := by
  intro h
  have hD : drinfeldBracket R (X ((), 1, 0)) (X ((), 0, 1)) = 0 := by
    simp only [drinfeldBracket, bivectorBracket, sklyaninBivector, Std.le_refl, ↓reduceIte,
      tensorToMatrix_classicalRPlus_eq, Fin.isValue, coordMatrix, sub_apply, mul_apply,
      map_apply, of_apply, Prod.mk.injEq, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, zero_ne_one, and_false, and_true, one_ne_zero, false_and, true_and,
      univ_unique, PUnit.default_eq_unit, C_0, mul_zero, add_zero, zero_add, zero_mul,
      sum_singleton, C_neg, mul_neg, C_two', sub_neg_eq_add, neg_mul, LinearMap.mk₂_apply,
      pderiv_X, ne_eq, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, mul_one,
      and_self]
    ring
  rw [← h, (stsBracket_da_cb R).2] at hD
  have := congrArg (eval fun v : Unit × Fin 2 × Fin 2 => if v = ((), 0, 0) then (1 : R) else 0) hD
  simp only [Fin.isValue, map_mul, eval_ofNat, eval_X, ↓reduceIte, mul_one, map_sub, Prod.mk.injEq,
    one_ne_zero, and_self, and_false, sub_zero, map_zero] at this
  exact Invertible.ne_zero (2 : R) this

/-- Brackets of an entry of the first matrix with an entry of the second one: `{a₀, a₁} = a₀ a₁`,
`{a₀, b₁} = 0`, `{b₀, a₁} = 2 a₀ b₁` and `{c₀, a₁} = 2 a₀ c₁`. The first of them does not vanish at
the identity.
Catalogue: qt-def-heisenberg-double-2. -/
theorem heisenbergDoubleBracket_mixed :
    heisenbergDoubleBracket R (X (0, 0, 0)) (X (1, 0, 0)) = X (0, 0, 0) * X (1, 0, 0) ∧
      heisenbergDoubleBracket R (X (0, 0, 0)) (X (1, 0, 1)) = 0 ∧
      heisenbergDoubleBracket R (X (0, 0, 1)) (X (1, 0, 0)) = 2 * (X (0, 0, 0) * X (1, 0, 1)) ∧
      heisenbergDoubleBracket R (X (0, 1, 0)) (X (1, 0, 0)) = 2 * (X (0, 0, 0) * X (1, 1, 0)) := by
  simp [heisenbergDoubleBracket, bivectorBracket_X_X, ComplementaryLemmas.HeisenbergDouble.bivector_mixed]

/-- Between the entries of one matrix the bracket is that of `SL₂^D`.
Catalogue: qt-def-heisenberg-double-2. -/
theorem heisenbergDoubleBracket_same_copy (a i j k l : Fin 2) :
    heisenbergDoubleBracket R (X (a, i, j)) (X (a, k, l)) =
      rename (fun v => (a, v.2)) (drinfeldBracket R (X ((), i, j)) (X ((), k, l))) := by
  rw [heisenbergDoubleBracket, drinfeldBracket, bivectorBracket_X_X, bivectorBracket_X_X,
    ComplementaryLemmas.HeisenbergDouble.bivector_same, Aux.sklyaninBivector_classicalRPlus, if_pos le_rfl]
  simp only [map_add, map_sub, apply_ite (rename _), map_neg, map_mul, rename_X, map_zero,
    map_ofNat]

/-- Each `det N(a)` is a Casimir of `heisenbergDoubleBracket`.
Catalogue: qt-def-heisenberg-double-2. -/
theorem heisenbergDoubleBracket_det (a : Fin 2) (f : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    heisenbergDoubleBracket R (coordMatrix (Fin 2) R a).det f = 0 := by
  have h := ComplementaryLemmas.HeisenbergDouble.bracket_det_sub_one R f a
  rw [map_sub, ← C_1, heisenbergDoubleBracket, bivectorBracket_C_right, sub_zero] at h
  rw [heisenbergDoubleBracket,
    bivectorBracket_swap (ComplementaryLemmas.HeisenbergDouble.bivector_swap R), h, neg_zero]

/-- Degenerate case: a constant Poisson-commutes with everything in `SL₂^D`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldPoissonAlgebra_algebraMap (c : R) (f : CoordinateRing Unit R) :
    (drinfeldPoissonAlgebra R).bracket (algebraMap R _ c) f = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  show Ideal.Quotient.mk _ (drinfeldBracket R (C c) f) = 0
  rw [drinfeldBracket, bivectorBracket_C_left, map_zero]

/-- Degenerate case: a constant Poisson-commutes with everything in `SL₂^STS`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsPoissonAlgebra_algebraMap (c : R) (f : CoordinateRing Unit R) :
    (stsPoissonAlgebra R).bracket (algebraMap R _ c) f = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  show Ideal.Quotient.mk _ (stsBracket R (C c) f) = 0
  rw [stsBracket, bivectorBracket_C_left, map_zero]

/-- Degenerate case: a constant Poisson-commutes with everything in the Heisenberg double.
Catalogue: qt-def-heisenberg-double-2. -/
theorem heisenbergDoublePoissonAlgebra_algebraMap (c : R) (f : CoordinateRing (Fin 2) R) :
    (heisenbergDoublePoissonAlgebra R).bracket (algebraMap R _ c) f = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  show Ideal.Quotient.mk _ (heisenbergDoubleBracket R (C c) f) = 0
  rw [heisenbergDoubleBracket, bivectorBracket_C_left, map_zero]

end Brackets

end Matrix.SpecialLinearGroup

namespace StarProduct

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- First order of a gauge equivalence: `μ'₁(a, b) = μ₁(a, b) + T₁(ab) − T₁(a) b − a T₁(b)`.
Catalogue: qt-def-gauge-equivalence. -/
theorem GaugeEquivalence.coeff_one {D D' : StarProduct k A} (G : D.GaugeEquivalence D')
    (a b : A) :
    D'.coeff 1 a b = D.coeff 1 a b + G.coeff 1 (a * b) - G.coeff 1 a * b - a * G.coeff 1 b := by
  have h := G.map_mul 1 a b
  simp only [Nat.sum_antidiagonal_succ, G.coeff_zero, zero_add, LinearMap.id_coe, id_eq,
    HasAntidiagonal.antidiagonal_zero, sum_singleton, D.coeff_zero, LinearMap.mul_apply_apply,
    D'.coeff_zero] at h
  first | linear_combination -h | linear_combination h

/-- The identity `T = id` is a gauge equivalence of any star product with itself (degenerate case).
Catalogue: qt-def-gauge-equivalence. -/
theorem GaugeEquivalence.refl_nonempty (D : StarProduct k A) : Nonempty (D.GaugeEquivalence D) := by
  refine ⟨{
    coeff := fun n => if n = 0 then LinearMap.id else 0
    coeff_zero := by simp only [↓reduceIte]
    map_mul := fun n a b => ?_ }⟩
  have hL : ∑ q ∈ antidiagonal n,
      (if q.1 = 0 then LinearMap.id else (0 : A →ₗ[k] A)) (D.coeff q.2 a b) = D.coeff n a b := by
    rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
    · simp only [↓reduceIte, LinearMap.id_coe, id_eq]
    · rintro ⟨i, j⟩ hq hne
      replace hq : i + j = n := by simpa using hq
      have hi : i ≠ 0 := by rintro rfl; simp_all
      simp only [hi, ↓reduceIte, LinearMap.zero_apply]
  have hR : ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2,
      D.coeff x.1 ((if y.1 = 0 then LinearMap.id else (0 : A →ₗ[k] A)) a)
        ((if y.2 = 0 then LinearMap.id else (0 : A →ₗ[k] A)) b) = D.coeff n a b := by
    rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
    · simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, ↓reduceIte, LinearMap.id_coe,
        id_eq]
    · rintro ⟨i, j⟩ hq hne
      replace hq : i + j = n := by simpa using hq
      have hj : j ≠ 0 := by rintro rfl; simp_all
      refine Finset.sum_eq_zero ?_
      rintro ⟨u, v⟩ huv
      replace huv : u + v = j := by simpa using huv
      by_cases hu : u = 0
      · have hv : v ≠ 0 := by omega
        simp only [hv, ↓reduceIte, LinearMap.zero_apply, map_zero]
      · simp only [hu, ↓reduceIte, LinearMap.zero_apply, map_zero]
  exact hL.trans hR.symm

/-- Gauge-equivalent star products induce the same Poisson bracket `{a, b} = μ₁(a, b) − μ₁(b, a)`.
Catalogue: qt-def-gauge-equivalence. -/
theorem GaugeEquivalence.bracket_eq {D D' : StarProduct k A} (G : D.GaugeEquivalence D') :
    D.bracket = D'.bracket := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  simp only [bracket, LinearMap.sub_apply, LinearMap.flip_apply, G.coeff_one a b, G.coeff_one b a,
    mul_comm b a]
  ring

end StarProduct

namespace Kauffman

open ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']
  {F'' : Type*} [TopologicalSpace F''] [ChartedSpace H F'']
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F × Set.Icc (-1 : ℝ) 1)} {R : Type*}
  [CommRing R] {ω : Rˣ}

/-- `N = C⁻¹ M(α)` with `C⁻¹ = [[0, -ω⁵], [ω, 0]]` and `M(α) = [[α₊₊, α₊₋], [α₋₊, α₋₋]]`
(`α_{ij}`: state `i` at the start `v`, `j` at `w`); fails for `C` in place of `C⁻¹`, or for
`α_{ji}` in place of `α_{ij}`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsMatrix_eq_inv_cartan_mul (h : S.IsPuncturedMonogon 1) {a : S.Edge} (α : S.Tangle)
    (hα : α.IsCornerArc o a a ∧ α.IsOfLiftType o .d) :
    stsMatrix S o R ω h α hα = !![0, -(ω : R) ^ 5; (ω : R), 0].map (algebraMap R _) *
      !![StatedSkeinAlgebra.arcClass S o R ω α 1 1, StatedSkeinAlgebra.arcClass S o R ω α 1 (-1);
        StatedSkeinAlgebra.arcClass S o R ω α (-1) 1,
        StatedSkeinAlgebra.arcClass S o R ω α (-1) (-1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stsMatrix, ComplementaryLemmas.cMatrixInvMul_eq, arcMatrix, Matrix.mul_apply, Algebra.smul_def]
  all_goals exact (neg_mul (α := StatedSkeinAlgebra S o R ω) _ _).symm

end Kauffman

namespace LieAlgebra.SpecialLinear

/-- `H v₊ = v₊`: the highest-weight vector `v₊` has `H`-weight `+1` (first coordinate, over `ℤ`);
fails for the opposite sign convention `H = [[-1, 0], [0, 1]]`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoH_mulVec_vPlus_zero : (slTwoH ℤ).1.mulVec (Pi.single 0 1) 0 = 1 := by
  norm_num [slTwoH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `[H, F] = 2F` (so `(H, F, E)` is an `sl₂`-triple), entry `(v₊, v₋)`, over `ℤ`; fails for
`H = [[-1, 0], [0, 1]]`, where `[H, F] = -2F`.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
theorem slTwoH_slTwoF_lie_zero_one :
    ((slTwoH ℤ).1 * (slTwoF ℤ).1 - (slTwoF ℤ).1 * (slTwoH ℤ).1) 0 1 = 2 := by
  norm_num [slTwoH, slTwoF, Matrix.mul_apply, Fin.sum_univ_two]

end LieAlgebra.SpecialLinear

namespace Matrix.SpecialLinearGroup

section PoissonAlgebras

open LieAlgebra.SpecialLinear MvPolynomial

variable (R : Type) [CommRing R] [Invertible (2 : R)]

/-- `SL₂^D` lives on `O[SL₂] = R[a, b, c, d]/(ad − bc − 1)`: `{ā, b̄} = −\overline{ab}` for the
classes of `a, b` (a bracket on `O[Mat₂]`, the determinant relation dropped, does not take them).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldPoissonAlgebra_bracket_mk :
    (drinfeldPoissonAlgebra R).bracket (Ideal.Quotient.mk _ (X ((), 0, 0)))
      (Ideal.Quotient.mk _ (X ((), 0, 1))) =
      -Ideal.Quotient.mk _ (X ((), 0, 0) * X ((), 0, 1)) :=
  drinfeldBracketSL_mk R

/-- `SL₂^STS` lives on `O[SL₂] = R[a, b, c, d]/(ad − bc − 1)`: `{c̄, d̄} = 2 \overline{ac}` for the
classes of `c, d` (a bracket on `O[Mat₂]`, the determinant relation dropped, does not take them).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsPoissonAlgebra_bracket_mk :
    (stsPoissonAlgebra R).bracket (Ideal.Quotient.mk _ (X ((), 1, 0)))
      (Ideal.Quotient.mk _ (X ((), 1, 1))) =
      Ideal.Quotient.mk _ (2 * X ((), 0, 0) * X ((), 1, 0)) := by
  show Ideal.Quotient.mk _ (stsBracket R (X ((), 1, 0)) (X ((), 1, 1))) = _
  rw [(stsBracket_generators R).1]
  rfl

/-- The Heisenberg double lives on `O[SL₂ × SL₂]`: the bracket of the classes of `b₀` and `a₁` is the
class of `2 a₀ b₁` (a bracket on `O[Mat₂ × Mat₂]`, the determinant relations dropped, does not take
them).
Catalogue: qt-def-heisenberg-double-2. -/
theorem heisenbergDoublePoissonAlgebra_bracket_mk :
    (heisenbergDoublePoissonAlgebra R).bracket (Ideal.Quotient.mk _ (X (0, 0, 1)))
      (Ideal.Quotient.mk _ (X (1, 0, 0))) =
      Ideal.Quotient.mk _ (2 * (X (0, 0, 0) * X (1, 0, 1))) := by
  show Ideal.Quotient.mk _ (heisenbergDoubleBracket R (X (0, 0, 1)) (X (1, 0, 0))) = _
  rw [(heisenbergDoubleBracket_mixed R).2.2.1]
  rfl

end PoissonAlgebras

end Matrix.SpecialLinearGroup

namespace StarProduct

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Agreement of `StarProduct.bracket` with the source's bracket `x ⋆ y − y ⋆ x = ħ {x, y}
(mod ħ²)`: for the star product `mulPowerSeries` on constants, the commutator has no `ħ⁰` term and
its `ħ¹` coefficient is `{x, y}`.
Catalogue: qt-def-deformation-quantization-2. -/
theorem starProduct_bracket_agreement (D : StarProduct k A) (x y : A) :
    PowerSeries.coeff 0 (D.mulPowerSeries (PowerSeries.C x) (PowerSeries.C y) -
        D.mulPowerSeries (PowerSeries.C y) (PowerSeries.C x)) = 0 ∧
      PowerSeries.coeff 1 (D.mulPowerSeries (PowerSeries.C x) (PowerSeries.C y) -
        D.mulPowerSeries (PowerSeries.C y) (PowerSeries.C x)) = D.bracket x y := by
  constructor
  · rw [map_sub, coeff_mulPowerSeries, coeff_mulPowerSeries]
    simp [D.coeff_zero, mul_comm]
  · simp [coeff_mulPowerSeries, Nat.sum_antidiagonal_succ, PowerSeries.coeff_C, D.coeff_zero,
      bracket_apply]

end StarProduct

namespace StarProduct.GaugePrep

open Nat

section General

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The general Leibniz rule for a derivation, `Dⁿ(x y) = Σ_{i+j=n} (n choose i) Dⁱx Dʲy`. -/
theorem iterate_derivation_mul (D : Derivation ℚ A A) (n : ℕ) (x y : A) :
    (⇑D)^[n] (x * y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] x * (⇑D)^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] x * (⇑D)^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, mul_comm]

/-- Iterates of a derivation are `ℚ`-linear. -/
theorem iterate_derivation_smul (D : Derivation ℚ A A) (n : ℕ) (r : ℚ) (x : A) :
    (⇑D)^[n] (r • x) = r • (⇑D)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.map_smul, ih]

/-- The coefficient `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb` of `m ∘ exp(ε D ⊗ E)`. -/
def expCoeff (D E : Derivation ℚ A A) (n : ℕ) : A →ₗ[ℚ] A →ₗ[ℚ] A :=
  ((n ! : ℚ)⁻¹) • (LinearMap.mul ℚ A).compl₁₂ ((D : A →ₗ[ℚ] A) ^ n) ((E : A →ₗ[ℚ] A) ^ n)

/-- `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb`. -/
theorem expCoeff_apply (D E : Derivation ℚ A A) (n : ℕ) (a b : A) :
    expCoeff D E n a b = (n ! : ℚ)⁻¹ • ((⇑D)^[n] a * (⇑E)^[n] b) := by
  simp [expCoeff, Module.End.pow_apply]

/-- The multinomial weight `1 / (r! s! j!)`. -/
theorem inv_factorial_mul_choose (r s j : ℕ) :
    ((r + s)! : ℚ)⁻¹ * ((j ! : ℚ)⁻¹ * ((r + s).choose r : ℚ)) =
      (r ! : ℚ)⁻¹ * (s ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹ := by
  rw [Nat.choose_symm_add]
  have h : (((r + s).choose s : ℕ) : ℚ) * r ! * s ! = (r + s)! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r s
  have hr : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero r)
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero s)
  have hC : (((r + s).choose s : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left s r)).ne'
  rw [← h]
  field_simp

/-- `μ_i(μ_j(a, b), c)` expanded by the Leibniz rule. -/
theorem expCoeff_expCoeff_left (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i (expCoeff D E j a b) c =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + j] a * (⇑D)^[q.2] ((⇑E)^[j] b) * (⇑E)^[q.1 + q.2] c) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑D) r j a]
  simp only [smul_mul_assoc]

/-- `μ_i(a, μ_j(b, c))` expanded by the Leibniz rule. -/
theorem expCoeff_expCoeff_right (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i a (expCoeff D E j b c) =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + q.2] a * ((⇑E)^[q.1] ((⇑D)^[j] b) * (⇑E)^[q.2 + j] c)) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, mul_sum, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑E) s j]
  simp only [mul_smul_comm]

/-- `m ∘ exp(ε D ⊗ E)` is associative when `D` and `E` commute. -/
theorem expCoeff_assoc (D E : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x)) (n : ℕ)
    (a b c : A) :
    ∑ p ∈ antidiagonal n, expCoeff D E p.1 (expCoeff D E p.2 a b) c =
      ∑ p ∈ antidiagonal n, expCoeff D E p.1 a (expCoeff D E p.2 b c) := by
  have hc : Function.Commute (⇑D) (⇑E) := hDE
  simp only [expCoeff_expCoeff_left, expCoeff_expCoeff_right]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2 + x.2.1, x.2.2), (x.1.2, x.2.1)⟩)
    (fun x => ⟨(x.2.2 + x.1.2, x.2.1), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rw [(hc.iterate_iterate s j) b, add_comm r j, ← mul_assoc]
    congr 1
    ring

/-- The coefficient `Tₙ = δⁿ / n!` of `T = exp(ħ δ)`. -/
def expGaugeCoeff (δ : Derivation ℚ A A) (n : ℕ) : A →ₗ[ℚ] A :=
  ((n ! : ℚ)⁻¹) • ((δ : A →ₗ[ℚ] A) ^ n)

/-- `Tₙ a = (1/n!) δⁿ a`. -/
theorem expGaugeCoeff_apply (δ : Derivation ℚ A A) (n : ℕ) (a : A) :
    expGaugeCoeff δ n a = (n ! : ℚ)⁻¹ • (⇑δ)^[n] a := by
  simp [expGaugeCoeff, Module.End.pow_apply]

/-- `T_i(μ_j(a, b))` expanded by the Leibniz rule. -/
theorem expGaugeCoeff_expCoeff (D E δ : Derivation ℚ A A) (i j : ℕ) (a b : A) :
    expGaugeCoeff δ i (expCoeff D E j a b) =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑δ)^[q.1] ((⇑D)^[j] a) * (⇑δ)^[q.2] ((⇑E)^[j] b)) := by
  rw [expGaugeCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]

/-- `μ_i(T_r a, T_s b)` with the scalars collected. -/
theorem expCoeff_expGaugeCoeff (D E δ : Derivation ℚ A A) (i r s : ℕ) (a b : A) :
    expCoeff D E i (expGaugeCoeff δ r a) (expGaugeCoeff δ s b) =
      ((i ! : ℚ)⁻¹ * (r ! : ℚ)⁻¹ * (s ! : ℚ)⁻¹) •
        ((⇑D)^[i] ((⇑δ)^[r] a) * (⇑E)^[i] ((⇑δ)^[s] b)) := by
  rw [expCoeff_apply, expGaugeCoeff_apply, expGaugeCoeff_apply, iterate_derivation_smul,
    iterate_derivation_smul, smul_mul_smul_comm, smul_smul, mul_assoc]

/-- `T = exp(ħ δ)` is multiplicative for `m ∘ exp(ħ D ⊗ E)` when `δ` commutes with `D` and
`E`. -/
theorem expGauge_map_mul (D E δ : Derivation ℚ A A) (hD : ∀ x, δ (D x) = D (δ x))
    (hE : ∀ x, δ (E x) = E (δ x)) (n : ℕ) (a b : A) :
    ∑ p ∈ antidiagonal n, expGaugeCoeff δ p.1 (expCoeff D E p.2 a b) =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2,
        expCoeff D E x.1 (expGaugeCoeff δ y.1 a) (expGaugeCoeff δ y.2 b) := by
  have hcD : Function.Commute (⇑δ) (⇑D) := hD
  have hcE : Function.Commute (⇑δ) (⇑E) := hE
  simp only [expGaugeCoeff_expCoeff, expCoeff_expGaugeCoeff]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2, x.1.1), x.2⟩) (fun x => ⟨(x.1.2, x.1.1), x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rfl
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rfl
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    simp only
    rw [(hcD.iterate_iterate r j) a, (hcE.iterate_iterate s j) b]
    congr 1
    ring

end General

open MvPolynomial

/-- The partial derivatives `∂/∂y` and `∂/∂x` of `ℚ[x, y]` commute. -/
theorem pderiv_one_pderiv_zero (f : MvPolynomial (Fin 2) ℚ) :
    pderiv 1 (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  have h : ⁅(pderiv 1 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
      (pderiv 0 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))⁆ = 0 := by
    refine derivation_ext fun i => ?_
    fin_cases i <;> simp [Derivation.commutator_apply]
  have := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _ => D f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

end StarProduct.GaugePrep

namespace StarProduct.GaugePrep

open Nat MvPolynomial

section General

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The star product `μ_ε = m ∘ exp(ε D ⊗ E)` of two commuting derivations.
Catalogue: qt-def-gauge-equivalence. -/
def expStarProduct (D E : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x)) :
    StarProduct ℚ A where
  coeff := expCoeff D E
  coeff_zero := by
    refine LinearMap.ext₂ fun a b => ?_
    simp [expCoeff_apply]
  assoc := expCoeff_assoc D E hDE

/-- The gauge automorphism `T = exp(ħ δ)` of `m ∘ exp(ħ D ⊗ E)`, for `δ` commuting with `D`
and `E`.
Catalogue: qt-def-gauge-equivalence. -/
def expGauge (D E δ : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x))
    (hD : ∀ x, δ (D x) = D (δ x)) (hE : ∀ x, δ (E x) = E (δ x)) :
    GaugeEquivalence (expStarProduct D E hDE) (expStarProduct D E hDE) where
  coeff := expGaugeCoeff δ
  coeff_zero := by
    ext a
    simp [expGaugeCoeff_apply]
  map_mul := expGauge_map_mul D E δ hD hE

end General

/-- The standard-ordered star product on `ℚ[x, y]` (`x = X 0`, `y = X 1`):
`f ⋆ g = Σₙ (ħⁿ / n!) ∂ʸⁿf ∂ˣⁿg`, the deformation quantization of the symplectic plane.
Catalogue: qt-def-gauge-equivalence. -/
def weylStar : StarProduct ℚ (MvPolynomial (Fin 2) ℚ) :=
  expStarProduct (pderiv 1) (pderiv 0) pderiv_one_pderiv_zero

/-- The standard-ordered star product is a genuine deformation: its bracket is `{y, x} = 1`.
Catalogue: qt-def-gauge-equivalence. -/
theorem weylStar_bracket : weylStar.bracket (X 1) (X 0) = 1 := by
  simp [weylStar, expStarProduct, expCoeff_apply]

/-- The translation `T f(x, y) = f(x + ħ, y)`, `T = exp(ħ ∂/∂x)`: a gauge equivalence of the
standard-ordered star product on `ℚ[x, y]` with itself, with `T₀ = id`, `T₁ = ∂/∂x ≠ 0`.
Catalogue: qt-def-gauge-equivalence. -/
def translationGauge_prepWitness : GaugeEquivalence weylStar weylStar :=
  expGauge (pderiv 1) (pderiv 0) (pderiv 0) pderiv_one_pderiv_zero
    (fun f => (pderiv_one_pderiv_zero f).symm) fun _ => rfl

/-- The translation gauge is not the identity: `T₁ x = 1`.
Catalogue: qt-def-gauge-equivalence. -/
theorem translationGauge_prepWitness_coeff_one_X :
    translationGauge_prepWitness.coeff 1 (X 0) = 1 := by
  simp [translationGauge_prepWitness, expGauge, expGaugeCoeff_apply]

end StarProduct.GaugePrep

namespace Matrix.SpecialLinearGroup

open MvPolynomial

/-- The coordinate matrix `N` of `O[Mat₂]` has determinant `ad − bc`; the zero matrix (the junk
value of a matrix-valued definition) has determinant `0` and the identity matrix has `1`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem coordMatrix_unit_det :
    (coordMatrix Unit ℚ ()).det =
      X ((), 0, 0) * X ((), 1, 1) - X ((), 0, 1) * X ((), 1, 0) := by
  simp [coordMatrix, Matrix.det_fin_two]

/-- Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem detIdeal_unit_mem_not_mem :
    (X ((), 0, 0) * X ((), 1, 1) - X ((), 0, 1) * X ((), 1, 0) - 1 :
        MvPolynomial (Unit × Fin 2 × Fin 2) ℚ) ∈ detIdeal Unit ℚ ∧
      (1 : MvPolynomial (Unit × Fin 2 × Fin 2) ℚ) ∉ detIdeal Unit ℚ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← coordMatrix_unit_det]
    exact Ideal.subset_span ⟨(), rfl⟩
  · have hle : detIdeal Unit ℚ ≤ RingHom.ker (MvPolynomial.eval fun x : Unit × Fin 2 × Fin 2 =>
        if x.2.1 = x.2.2 then (1 : ℚ) else 0) := by
      unfold detIdeal
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      simp [coordMatrix, Matrix.det_fin_two]
    simpa using hle h

/-- In `O[SL₂] = CoordinateRing Unit ℚ` the relation `ad − bc = 1` holds and `1 ≠ 0`: the ring is
neither the one-point ring (the junk value of a carrier) nor the unquotiented `O[Mat₂]`.
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem coordinateRing_unit_det_eq_one :
    (Ideal.Quotient.mk (detIdeal Unit ℚ)
        (X ((), 0, 0) * X ((), 1, 1) - X ((), 0, 1) * X ((), 1, 0)) : CoordinateRing Unit ℚ) = 1 ∧
      (1 : CoordinateRing Unit ℚ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (detIdeal Unit ℚ)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact detIdeal_unit_mem_not_mem.1
  · have : Nontrivial (CoordinateRing Unit ℚ) :=
      Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one _).2 detIdeal_unit_mem_not_mem.2)
    exact one_ne_zero

end Matrix.SpecialLinearGroup

namespace ComplementaryLemmas.HeisenbergDouble

open MvPolynomial Matrix.SpecialLinearGroup

section Symplectic

variable (k : Type) [Field k]

/-- At the identity the bracket of the Heisenberg double is non-degenerate on the entries `a`, `b`,
`c` of the two matrices, which are local coordinates there. So the Poisson structure is symplectic at
the identity, and hence at almost every point. -/
theorem bracket_one_nondegenerate [Invertible (2 : k)] (v : Fin 2 → Fin 3 → k)
    (h : ∀ b m, ∑ a, ∑ l, v a l * eval (fun x => if x.2.1 = x.2.2 then 1 else 0)
      (heisenbergDoubleBracket k (X (a, ![(0, 0), (0, 1), (1, 0)] l))
        (X (b, ![(0, 0), (0, 1), (1, 0)] m))) = 0) : v = 0 := by
  have h₂ : (2 : k) ≠ 0 := Invertible.ne_zero 2
  have hs (i j l m : Fin 2) := bivector_swap k (0, i, j) (1, l, m)
  simp only [heisenbergDoubleBracket, bivectorBracket_X_X, Fin.forall_fin_succ,
    Fin.sum_univ_succ] at h
  simp [hs, bivector_same, bivector_mixed, h₂] at h
  ext a l
  fin_cases a <;> fin_cases l <;> simp [h]

/-- A function on `SL₂ × SL₂` that commutes with every function for the bracket of the Heisenberg
double is a constant. -/
theorem bracket_eq_zero_iff [CharZero k] [Invertible (2 : k)] (f : CoordinateRing (Fin 2) k) :
    (∀ g, (heisenbergDoublePoissonAlgebra k).bracket f g = 0) ↔ ∃ c, f = algebraMap k _ c := by
  have swap (f g : CoordinateRing (Fin 2) k) : (heisenbergDoublePoissonAlgebra k).bracket f g =
      -(heisenbergDoublePoissonAlgebra k).bracket g f := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    refine (congrArg (Ideal.Quotient.mk _) (bivectorBracket_swap (bivector_swap k) g f)).trans ?_
    exact map_neg _ _
  constructor
  · intro h
    refine exists_eq_algebraMap_of_bracket_eq_zero (I := detIdeal (Fin 2) k)
      (B := (heisenbergDoublePoissonAlgebra k).bracket)
      (x := fun a i j => Ideal.Quotient.mk _ (X (a, i, j))) ?_ (fun _ _ _ => rfl) (fun f g h => ?_)
      (fun a i j l m => ?_) (fun i j l m => ?_) (fun i j l m => swap _ _)
      (fun a i j => by rw [swap, h, neg_zero])
    · simp [detIdeal, coordMatrix, Matrix.det_fin_two]
    · rw [(heisenbergDoublePoissonAlgebra k).leibniz]
      ring
    · refine (congrArg (Ideal.Quotient.mk _) ((bivectorBracket_X_X _ _ _).trans
        (bivector_same k a i j l m))).trans ?_
      simp only [map_add, map_sub, apply_ite (Ideal.Quotient.mk _), map_neg, map_mul, map_zero,
        map_ofNat]
      rfl
    · refine (congrArg (Ideal.Quotient.mk _) ((bivectorBracket_X_X _ _ _).trans
        (bivector_mixed k i j l m))).trans ?_
      simp only [map_add, apply_ite (Ideal.Quotient.mk _), map_neg, map_mul, map_zero, map_ofNat]
      rfl
  · rintro ⟨c, rfl⟩ g
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    refine (congrArg (Ideal.Quotient.mk _) (bivectorBracket_C_left _ c g)).trans (map_zero _)

end Symplectic

end ComplementaryLemmas.HeisenbergDouble

namespace ComplementaryLemmas

open ArcExchange Kauffman

/-- The determinant relation `ad - q⁻² bc = 1` of `O_q[SL₂^STS]` for the entries of `N = C⁻¹ M`,
written in the stated arcs, is `α₋₋ α₊₊ - q² α₊₋ α₋₊ = A`, where `A = ω²` and `q = ω⁴`. The entries
`α₊₋` and `α₋₊` commute. -/
theorem cMatrixInvMul_det {K : Type} [Field K] (ω : Kˣ) {B : Type} [Ring B] [Algebra K B]
    (M : Matrix ℤˣ ℤˣ B) (h : M 1 (-1) * M (-1) 1 = M (-1) 1 * M 1 (-1)) :
    cMatrixInvMul ω M 0 0 * cMatrixInvMul ω M 1 1 -
        ((ω : K) ^ 8)⁻¹ • (cMatrixInvMul ω M 0 1 * cMatrixInvMul ω M 1 0) = 1 ↔
      M (-1) (-1) * M 1 1 - (ω : K) ^ 8 • (M 1 (-1) * M (-1) 1) = algebraMap K B ((ω : K) ^ 2) := by
  have e : cMatrixInvMul ω M 0 0 * cMatrixInvMul ω M 1 1 -
      ((ω : K) ^ 8)⁻¹ • (cMatrixInvMul ω M 0 1 * cMatrixInvMul ω M 1 0) =
      ((ω : K) ^ 2)⁻¹ • (M (-1) (-1) * M 1 1 - (ω : K) ^ 8 • (M 1 (-1) * M (-1) 1)) := by
    have h₀ : (ω : K) ≠ 0 := ω.ne_zero
    simp only [cMatrixInvMul_eq, h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, smul_mul_smul_comm]
    match_scalars <;> field_simp
  rw [e, inv_smul_eq_iff₀ (pow_ne_zero 2 ω.ne_zero), Algebra.algebraMap_eq_smul_one]

/-- The commutation relations of the entries `a, b, c, d` of `N = C⁻¹ M(α)`, for the corner arc `α` of
`m₁`. To first order in `ħ`, for `q = exp ħ`, they are the brackets of `SL₂^STS`
(`Matrix.SpecialLinearGroup.stsBracket_generators` and `stsBracket_da_cb`). They follow from the
exchange relation of case `x` for two parallel copies of the reversed arc, which has the type `e` and
the transposed matrix of stated arcs. -/
theorem cMatrixInvMul_relations {K : Type} [Field K] (ω : Kˣ) {B : Type} [Ring B] [Algebra K B]
    (M : Matrix ℤˣ ℤˣ B) (h : arcExchangeRelation K ω .x (arcMatrixN K ω .e M.transpose)
      (arcMatrixN K ω .e M.transpose)) :
    let q := (ω : K) ^ 4
    let a := cMatrixInvMul ω M 0 0
    let b := cMatrixInvMul ω M 0 1
    let c := cMatrixInvMul ω M 1 0
    let d := cMatrixInvMul ω M 1 1
    c * d - d * c = (1 - (q ^ 2)⁻¹) • (a * c) ∧ d * b - b * d = (1 - (q ^ 2)⁻¹) • (b * a) ∧
      d * a = a * d ∧ b * a = q ^ 2 • (a * b) ∧ a * c = q ^ 2 • (c * a) ∧
      c * b - b * c = (1 - (q ^ 2)⁻¹) • (a * a) + (1 - q ^ 2) • (a * d) := by
  have h₀ : (ω : K) ≠ 0 := ω.ne_zero
  simp only [arcExchangeRelation, arcMatrixN] at h
  rw [← Matrix.mul_one (_ * (rMatrix K (ω ^ 2)).map _)] at h
  conv_rhs at h => rw [← Matrix.mul_one (_ * _)]
  simp only [← Matrix.ext_iff, Prod.forall, forall_units, Matrix.mul_assoc, rMatrix_mul,
    rMatrix_inv_mul, one_kronecker_mul, cMatrix_inv_mul] at h
  simp at h
  obtain ⟨⟨⟨⟨-, h₁⟩, -⟩, ⟨h₂, h₃⟩, -, h₄⟩, ⟨⟨-, h₅⟩, -⟩, h₆, -⟩ := h
  simp only [cMatrixInvMul_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, mul_neg, smul_mul_smul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -((ω : K) ^ 4)⁻¹ • h₂
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ((ω : K) ^ 4)⁻¹ • h₁
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) h₃
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(ω : K) ^ 8 • h₄
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(ω : K) ^ 8 • h₆
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(ω : K) ^ 4 • h₅ +
      (1 - (ω : K) ^ 8) • h₃

end ComplementaryLemmas
