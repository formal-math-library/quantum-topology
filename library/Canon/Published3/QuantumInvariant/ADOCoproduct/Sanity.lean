/-
Tests for the matrix of `F` on tensor products of the modules `V_α`.
-/
import Canon.Published3.QuantumInvariant.ADOCoproduct
import Canon.Lemmas.Links3.QuantumGroup.UnrolledIterComul

/-!
# Tests for `Published3.ADO.coproductF`

* The entries: `F` raises the index of one factor by one, and the factors before it contribute
  the scalars by which `K⁻¹` acts on them.
* Small cases: no factors, one factor, and two factors, where the matrix is that of `F` on the
  official tensor product of two representations.
* An example at `r = 2`, which tells the coproduct from the opposite one.
-/

namespace Published3.ADO.CoproductFSanity

open QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

/-- The entries as products of entries of the matrices of the single factors: the sum over the
places `i` of the tensor products with `F` in the place `i`, with `K⁻¹` in the places before `i`
and the identity in the places after `i`. -/
theorem coproductF_eq_sum_prod (r : ℕ) {m : ℕ} (α : Fin m → ℂ) (t s : Fin m → Fin r) :
    coproductF r α t s = ∑ i : Fin m, ∏ j : Fin m,
      (if j < i then hwKinv r r (α j + r - 1) else if j = i then hwF r else 1) (t j) (s j) := by
  unfold coproductF
  rw [UnrolledSl2.iterComul_F, map_sum, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.lift.tprod, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    MultilinearMap.compLinearMap_apply, PiTensorProduct.mapMultilinear_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_repr]
  split_ifs
  · change (typicalModule r (α j)).obj.ρ Kinv (Pi.single (s j) 1) (t j) = _
    rw [highestWeightRep_Kinv, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  · change (typicalModule r (α j)).obj.ρ F (Pi.single (s j) 1) (t j) = _
    rw [highestWeightRep_F, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  · change (typicalModule r (α j)).obj.ρ 1 (Pi.single (s j) 1) (t j) = _
    rw [map_one, Module.End.one_apply, Matrix.one_apply, Pi.single_apply]

/-- **The entries.** The state `s` goes to the sum, over the places `i` with `s i + 1 < r`, of the
states with the index at `i` raised by one, each with the coefficient
`∏_(j < i) q ^ (-(α_j + r - 1 - 2 s_j))`. -/
theorem coproductF_apply (r : ℕ) {m : ℕ} (α : Fin m → ℂ) (t s : Fin m → Fin r) :
    coproductF r α t s = ∑ i : Fin m,
      if (t i : ℕ) = s i + 1 ∧ ∀ j, j ≠ i → t j = s j then
        ∏ j ∈ Finset.Iio i, CGP.qPow r (-(α j + r - 1 - 2 * (s j : ℕ))) else 0 := by
  rw [coproductF_eq_sum_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · refine (Finset.prod_subset_one_on_sdiff (Finset.subset_univ _) (fun j hj => ?_)
      fun j hj => ?_).symm
    · have hj' : ¬ j < i := by simpa using hj
      rw [if_neg hj']
      split_ifs with hji
      · rw [hji, hwF, Matrix.of_apply, if_pos h.1]
      · rw [h.2 j hji, Matrix.one_apply_eq]
    · have hj' : j < i := by simpa using hj
      rw [if_pos hj', h.2 j hj'.ne, hwKinv, Matrix.diagonal_apply_eq]
  · rw [not_and_or, not_forall] at h
    rcases h with h | ⟨j, hj⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg (lt_irrefl i), if_pos rfl, hwF, Matrix.of_apply, if_neg h]
    · rw [Classical.not_imp] at hj
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [if_neg hj.1]
      split_ifs
      · rw [hwKinv, Matrix.diagonal_apply_ne _ hj.2]
      · rw [Matrix.one_apply_ne hj.2]

/-- On no factors `F` acts by zero, through the counit. -/
theorem coproductF_zero (r : ℕ) (α : Fin 0 → ℂ) : coproductF r α = 0 := by
  ext t s
  simp [coproductF_apply]

/-- On one factor the matrix is that of `F` on `V_α`: `F v_j = v_(j+1)`. -/
theorem coproductF_one (r : ℕ) (α : ℂ) (i j : Fin r) :
    coproductF r ![α] ![i] ![j] = if (i : ℕ) = j + 1 then 1 else 0 := by
  rw [coproductF_eq_sum_prod]
  simp [hwF]

/-- On two factors the matrix is that of `F` on the official tensor product `V_α ⊗ V_β`, in the
basis of the vectors `v_i ⊗ v_j`. -/
theorem coproductF_two (r : ℕ) (α β : ℂ) (i i' j j' : Fin r) :
    coproductF r ![α, β] ![i', j'] ![i, j] =
      ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
        ((Hopf.FDRep.tensor (typicalModule r α).obj (typicalModule r β).obj).ρ F
          ((Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) (i', j') := by
  change _ = ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
    (Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ F
      ((Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) (i', j')
  rw [tensorRep_F, highestWeightRep_F, highestWeightRep_F, highestWeightRep_Kinv,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    Finsupp.add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, coproductF_eq_sum_prod]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
    lt_self_iff_false, ↓reduceIte, not_lt_zero, one_ne_zero, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, zero_lt_one, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Pi.basisFun_repr, Matrix.col_apply, smul_eq_mul, LinearMap.id_coe, id_eq,
    Pi.single_apply, ite_mul, one_mul, zero_mul]
  ring

/-- At `r = 2`, on `V_α ⊗ V_β`, the vector `v_0 ⊗ v_0` goes to
`v_1 ⊗ v_0 + q ^ (-(α + 1)) v_0 ⊗ v_1`: the scalar stands at the term in which `F` acts on the
second factor. -/
theorem coproductF_level_two (α β : ℂ) :
    coproductF 2 ![α, β] ![1, 0] ![0, 0] = 1 ∧
      coproductF 2 ![α, β] ![0, 1] ![0, 0] = CGP.qPow 2 (-(α + 1)) := by
  have h : α + (2 : ℕ) - 1 - 2 * ((0 : Fin 2) : ℕ) = α + 1 := by
    rw [Fin.val_zero]
    push_cast
    ring
  constructor
  · rw [coproductF_eq_sum_prod]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, hwF, hwKinv]
  · rw [coproductF_eq_sum_prod, ← h]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, hwF, hwKinv]

end Published3.ADO.CoproductFSanity
