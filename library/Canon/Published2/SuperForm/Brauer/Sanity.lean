/-
Tests for the Brauer generators on a tensor power.
-/
import Canon.Algebra.Lie.Bialgebra.RMatrix.Sanity
import Canon.Lemmas.Links2.TensorPower.ThreeFactors
import Canon.LieSuper.Supertrace.Sanity
import Canon.LinearAlgebra.TensorPowerSite.Sanity
import Canon.Published2.SuperForm.Brauer
import Canon.Published2.SuperForm.Orthosymplectic.Sanity
import Canon.Published2.SuperLinear.Coordinates.Sanity
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super.Sanity

/-!
# Tests for the Brauer generators

The value on a pure tensor in any basis, the relations of the Brauer algebra, with the
superdimension as the value of a loop for an orthosymplectic form.
-/

namespace Published2.SuperForm.BrauerSanity

open LieSuperalgebraB OrthosymplecticSanity SuperLinear
open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)

/-- Value. On a pure tensor `e_i` contracts the factors `i` and `i + 1` and inserts the sum of
`b_a ⊗ b^a`, for any basis `b` and the basis dual to it for the form. -/
theorem brauerGenerator_tprod {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (n : ℕ) (i : Fin (n - 1)) (p q : Fin n) (hp : (p : ℕ) = i) (hq : (q : ℕ) = i + 1)
    (v : Fin n → V) :
    brauerGenerator B hB n i (PiTensorProduct.tprod K v) =
      B (v p) (v q) • ∑ a, PiTensorProduct.tprod K
        (Function.update (Function.update v p (b a)) q (B.dualBasis hB b a)) := by
  have hpq : p ≠ q := fun h => by rw [h] at hp; omega
  rw [brauerGenerator, TensorPower.adjacentOperator_tprod i hpq hp hq, contraction,
    LinearMap.smulRight_apply, TensorProduct.lift.tmul, map_smul,
    RMatrixSanity.casimirTensor_eq_sum_basis hB b, map_sum]
  simp only [TensorPower.insertTwo_tmul]

omit [FiniteDimensional K V] in
private lemma dualBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (z : V) (a : ι) : B (B.dualBasis hB b a) z = b.repr z a := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma left_tmul (x y z : V) :
    (TensorProduct.assoc K V V V).conj ((contraction B hB).rTensor V) (x ⊗ₜ (y ⊗ₜ z)) =
      B x y • ∑ a, Module.finBasis K V a ⊗ₜ[K]
        (B.dualBasis hB (Module.finBasis K V) a ⊗ₜ[K] z) := by
  simp [LinearEquiv.conj_apply, contraction, LinearMap.BilinForm.casimirTensor,
    ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]

private lemma right_tmul (x y z : V) :
    (contraction B hB).lTensor V (x ⊗ₜ (y ⊗ₜ z)) =
      B y z • ∑ a, x ⊗ₜ[K] (Module.finBasis K V a ⊗ₜ[K]
        B.dualBasis hB (Module.finBasis K V) a) := by
  simp [contraction, LinearMap.BilinForm.casimirTensor, TensorProduct.tmul_sum]

private lemma right_sum (z : V) :
    (contraction B hB).lTensor V (∑ a, Module.finBasis K V a ⊗ₜ[K]
        (B.dualBasis hB (Module.finBasis K V) a ⊗ₜ[K] z)) =
      ∑ a, z ⊗ₜ[K] (Module.finBasis K V a ⊗ₜ[K] B.dualBasis hB (Module.finBasis K V) a) := by
  have h : ∑ a, B (B.dualBasis hB (Module.finBasis K V) a) z • Module.finBasis K V a = z := by
    simp only [dualBasis_apply, Module.Basis.sum_repr]
  simp only [map_sum, right_tmul, ← TensorProduct.tmul_sum, TensorProduct.smul_tmul',
    ← TensorProduct.sum_tmul, h]

private lemma left_sum (z : V) :
    (TensorProduct.assoc K V V V).conj ((contraction B hB).rTensor V)
        (∑ a, z ⊗ₜ[K] (Module.finBasis K V a ⊗ₜ[K] B.dualBasis hB (Module.finBasis K V) a)) =
      ∑ a, Module.finBasis K V a ⊗ₜ[K]
        (B.dualBasis hB (Module.finBasis K V) a ⊗ₜ[K] z) := by
  have h : ∑ a, B z (Module.finBasis K V a) • B.dualBasis hB (Module.finBasis K V) a = z := by
    conv_rhs => rw [← (B.dualBasis hB (Module.finBasis K V)).sum_repr z]
    simp only [LinearMap.BilinForm.dualBasis_repr_apply]
  simp only [map_sum, left_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, h]

/-- Property. `e_i e_{i+1} e_i = e_i`. -/
theorem brauerGenerator_mul_succ_mul (n : ℕ) (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1) :
    brauerGenerator B hB n i * brauerGenerator B hB n j * brauerGenerator B hB n i =
      brauerGenerator B hB n i := by
  refine TensorPowerThree.adjacentOperator_left_right_left i j hij _ _ _ _ ?_
  refine TensorProduct.ext_threefold' fun x y z => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, left_tmul, map_smul, map_smul, right_sum,
    left_sum]

/-- Property. `e_{i+1} e_i e_{i+1} = e_{i+1}`. -/
theorem brauerGenerator_succ_mul_mul_succ (n : ℕ) (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1) :
    brauerGenerator B hB n j * brauerGenerator B hB n i * brauerGenerator B hB n j =
      brauerGenerator B hB n j := by
  refine TensorPowerThree.adjacentOperator_right_left_right i j hij _ _ _ _ ?_
  refine TensorProduct.ext_threefold' fun x y z => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, right_tmul, map_smul, map_smul, left_sum,
    right_sum]

/-- Property. Generators at places that do not meet commute. -/
theorem brauerGenerator_comm (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    brauerGenerator B hB n i * brauerGenerator B hB n j =
      brauerGenerator B hB n j * brauerGenerator B hB n i :=
  TensorPower.adjacentOperator_comm i j hij _ _

variable {B} {S : SuperVectorSpace K V} (h : IsOrthosymplectic S B)

include h

omit [FiniteDimensional K V] in
private lemma apply_eq_parity (x y : V) :
    B x y = B (LieSuper.parityOperator S.part S.isCompl y) x := by
  obtain ⟨x0, x1, hx0, hx1, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint x
  obtain ⟨y0, y1, hy0, hy1, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint y
  rw [map_add (LieSuper.parityOperator _ _), LieSuper.parityOperator_apply_of_mem_zero _ _ hy0,
    LieSuper.parityOperator_apply_of_mem_one _ _ hy1]
  simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
    (h.orthogonal x0 hx0 y1 hy1).1, (h.orthogonal x0 hx0 y1 hy1).2, (h.orthogonal y0 hy0 x1 hx1).1,
    (h.orthogonal y0 hy0 x1 hx1).2, h.symm x0 hx0 y0 hy0, h.skew x1 hx1 y1 hy1]
  ring

private lemma lift_casimirTensor :
    TensorProduct.lift B (B.casimirTensor h.nondegenerate) =
      (Module.finrank K (S.part 0) : K) - Module.finrank K (S.part 1) := by
  rw [← LieSuper.SupertraceSanity.supertrace_one_eq S.part S.isCompl, LieSuper.supertrace,
    LinearMap.comp_apply, LinearMap.mul_apply', mul_one, LinearMap.trace_eq_matrix_trace K
      (B.dualBasis h.nondegenerate (Module.finBasis K V)), Matrix.trace,
    LinearMap.BilinForm.casimirTensor, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.lift.tmul, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.BilinForm.dualBasis_repr_apply, apply_eq_parity h]

private lemma contraction_mul_self :
    contraction B h.nondegenerate * contraction B h.nondegenerate =
      ((Module.finrank K (S.part 0) : K) - Module.finrank K (S.part 1)) •
        contraction B h.nondegenerate := by
  refine LinearMap.ext fun t => ?_
  simp only [contraction, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul,
    lift_casimirTensor h, LinearMap.smul_apply, smul_smul]
  rw [mul_comm]

/-- Property. For an orthosymplectic form `e_i² = (dim V₀ - dim V₁) e_i`. -/
theorem brauerGenerator_mul_self (n : ℕ) (i : Fin (n - 1)) :
    brauerGenerator B h.nondegenerate n i * brauerGenerator B h.nondegenerate n i =
      ((Module.finrank K (S.part 0) : K) - Module.finrank K (S.part 1)) •
        brauerGenerator B h.nondegenerate n i := by
  rw [brauerGenerator, ← TensorPower.AdjacentOperatorSanity.adjacentOperator_mul,
    ← TensorPower.AdjacentOperatorSanity.adjacentOperator_smul, contraction_mul_self h]

omit [FiniteDimensional K V] in
private lemma lift_comp_superSwap [DirectSum.Decomposition S.part] :
    TensorProduct.lift B ∘ₗ (TensorProduct.superSwap S.part).toLinearMap =
      TensorProduct.lift B := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨x0, x1, hx0, hx1, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint x
  obtain ⟨y0, y1, hy0, hy1, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, LieSuperWeightSanity.superSwap_tmul_of_odd _ hx1 hy1,
    LieSuperWeightSanity.superSwap_tmul_of_even_left _ hx0 hy0,
    LieSuperWeightSanity.superSwap_tmul_of_even_left _ hx0 hy1,
    LieSuperWeightSanity.superSwap_tmul _ hx1 hy0]
  simp [(h.orthogonal x0 hx0 y1 hy1).1, (h.orthogonal x0 hx0 y1 hy1).2,
    (h.orthogonal y0 hy0 x1 hx1).1, (h.orthogonal y0 hy0 x1 hx1).2, h.symm x0 hx0 y0 hy0,
    h.skew x1 hx1 y1 hy1]

/-- Property. For an orthosymplectic form a signed exchange of the factors `i` and `i + 1` before
`e_i` has no effect. -/
theorem brauerGenerator_mul_superSwap [DirectSum.Decomposition S.part] (n : ℕ) (i : Fin (n - 1)) :
    brauerGenerator B h.nondegenerate n i *
        TensorPower.adjacentOperator K V n i (TensorProduct.superSwap S.part) =
      brauerGenerator B h.nondegenerate n i := by
  rw [brauerGenerator, ← TensorPower.AdjacentOperatorSanity.adjacentOperator_mul]
  congr 1
  refine LinearMap.ext fun t => ?_
  have ht := LinearMap.congr_fun (lift_comp_superSwap h) t
  rw [LinearMap.comp_apply] at ht
  rw [contraction, Module.End.mul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, ht]

omit [FiniteDimensional K V] in
private lemma mem_part_of_orthogonal {i : ZMod 2} {x : V}
    (hx : ∀ y ∈ S.part (i + 1), B x y = 0) : x ∈ S.part i := by
  obtain ⟨x0, x1, hx0, hx1, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint x
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl
  · have h1 : x1 = 0 := h.nondegenerate.1 x1 fun y => by
      obtain ⟨y0, y1, hy0, hy1, rfl⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint y
      have h2 := hx y1 hy1
      rw [map_add, LinearMap.add_apply, (h.orthogonal x0 hx0 y1 hy1).1, zero_add] at h2
      rw [map_add, h2, (h.orthogonal y0 hy0 x1 hx1).2, add_zero]
    rwa [h1, add_zero]
  · have h0 : x0 = 0 := h.nondegenerate.1 x0 fun y => by
      obtain ⟨y0, y1, hy0, hy1, rfl⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint y
      have h2 := hx y0 hy0
      rw [map_add, LinearMap.add_apply, (h.orthogonal y0 hy0 x1 hx1).2, add_zero] at h2
      rw [map_add, h2, (h.orthogonal x0 hx0 y1 hy1).1, add_zero]
    rwa [h0, zero_add]

private lemma superSwap_casimirTensor [DirectSum.Decomposition S.part] :
    TensorProduct.superSwap S.part (B.casimirTensor h.nondegenerate) =
      B.casimirTensor h.nondegenerate := by
  let b := ((Module.finBasis K (S.part 0)).prod (Module.finBasis K (S.part 1))).map
    (Submodule.prodEquivOfIsCompl _ _ S.isCompl)
  have hb0 : ∀ i, b (.inl i) ∈ S.part 0 := fun i => by simp [b]
  have hb1 : ∀ i, b (.inr i) ∈ S.part 1 := fun i => by simp [b]
  let d := B.dualBasis h.nondegenerate b
  have hd0 : ∀ i, d (.inl i) ∈ S.part 0 := fun i => mem_part_of_orthogonal h fun y hy => by
    have hy' := Submodule.prodEquivOfIsCompl_symm_apply_right _ _ S.isCompl ⟨y, hy⟩
    simp [d, b, dualBasis_apply, hy']
  have hd1 : ∀ i, d (.inr i) ∈ S.part 1 := fun i => mem_part_of_orthogonal h fun y hy => by
    have hy' := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ S.isCompl ⟨y, hy⟩
    simp [d, b, dualBasis_apply, hy']
  have hd : ∀ a, B.dualBasis h.nondegenerate d a = LieSuper.parityOperator S.part S.isCompl (b a) :=
    congrFun ((LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun i j => by
      rw [← apply_eq_parity h, LinearMap.BilinForm.apply_dualBasis_left]
      simp only [eq_comm])
  conv_lhs => rw [RMatrixSanity.casimirTensor_eq_sum_basis h.nondegenerate b]
  rw [RMatrixSanity.casimirTensor_eq_sum_basis h.nondegenerate d, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd]
  rcases a with a | a
  · rw [LieSuperWeightSanity.superSwap_tmul_of_even_left _ (hb0 a) (hd0 a),
      LieSuper.parityOperator_apply_of_mem_zero _ _ (hb0 a)]
  · rw [LieSuperWeightSanity.superSwap_tmul_of_odd _ (hb1 a) (hd1 a),
      LieSuper.parityOperator_apply_of_mem_one _ _ (hb1 a), TensorProduct.tmul_neg]

/-- Property. For an orthosymplectic form a signed exchange of the factors `i` and `i + 1` after
`e_i` has no effect. -/
theorem superSwap_mul_brauerGenerator [DirectSum.Decomposition S.part] (n : ℕ) (i : Fin (n - 1)) :
    TensorPower.adjacentOperator K V n i (TensorProduct.superSwap S.part) *
        brauerGenerator B h.nondegenerate n i =
      brauerGenerator B h.nondegenerate n i := by
  rw [brauerGenerator, ← TensorPower.AdjacentOperatorSanity.adjacentOperator_mul]
  congr 1
  refine LinearMap.ext fun t => ?_
  rw [contraction, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, LinearEquiv.coe_coe,
    superSwap_casimirTensor h]

omit h in
/-- Value. On the odd plane `ℚ^(0|2)` with the standard form the square of the operator on two
factors is `-2` times the operator. -/
theorem contraction_odd_plane (hB : (standardForm ℚ 0 1).Nondegenerate) :
    contraction (standardForm ℚ 0 1) hB * contraction (standardForm ℚ 0 1) hB =
      (-2 : ℚ) • contraction (standardForm ℚ 0 1) hB := by
  have h0 : Fintype.card {a // blockParity (Fin 0) (Fin 1 ⊕ Fin 1) a = 0} = 0 := by decide
  have h1 : Fintype.card {a // blockParity (Fin 0) (Fin 1 ⊕ Fin 1) a = 1} = 2 := by decide
  rw [contraction_mul_self (isOrthosymplectic_standardForm 0 1), CoordinatesSanity.finrank_part,
    CoordinatesSanity.finrank_part, h0, h1, Nat.cast_zero, zero_sub, Nat.cast_ofNat]

end Published2.SuperForm.BrauerSanity
