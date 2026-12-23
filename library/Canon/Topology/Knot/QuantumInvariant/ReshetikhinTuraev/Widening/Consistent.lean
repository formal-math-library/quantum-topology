import Canon.Topology.Knot.QuantumInvariant.ReshetikhinTuraev.Widening.SpecialLinear

/-!
# The matrices of type A give an invariant of framed oriented tangles

`ComplementaryLemmas.ReshetikhinTuraev.isConsistent_slNTangleData`: over every commutative ring, for every
`N` and every unit `s`, the matrices of the standard representation of the quantum group of type A
give an invariant of framed oriented tangles.  For `N = 2` they are the matrices `sl2TangleData s`.
-/

namespace ComplementaryLemmas.ReshetikhinTuraev

open TangleGenerator _root_.ReshetikhinTuraev TensorProduct

variable {k : Type*} [CommRing k] {N : ℕ} (s : kˣ)

theorem slNRMatrix_mul_slNRMatrixInv : slNRMatrix N s * slNRMatrixInv N s = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hs := s.inv_mul
  have hq := param_mul_paramInv (N := N) s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, slNRMatrix_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, slNRMatrixInv_apply, Prod.mk.injEq,
    swapCoeff, stayCoeff, swapCoeffInv, stayCoeffInv, triangle]
  grind

theorem slNRMatrixInv_mul_slNRMatrix : slNRMatrixInv N s * slNRMatrix N s = 1 :=
  mul_eq_one_comm.1 (slNRMatrix_mul_slNRMatrixInv s)

/-- The `R`-matrix at the tensor product of two basis vectors. -/
theorem toLin_slNRMatrix (a b : Fin N) :
    Matrix.toLin ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N)))
      ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))) (slNRMatrix N s)
      (Pi.basisFun k (Fin N) a ⊗ₜ Pi.basisFun k (Fin N) b) =
      swapCoeff s a b • (Pi.basisFun k (Fin N) b ⊗ₜ Pi.basisFun k (Fin N) a) +
        stayCoeff s a b • (Pi.basisFun k (Fin N) a ⊗ₜ Pi.basisFun k (Fin N) b) := by
  rw [← Module.Basis.tensorProduct_apply, Matrix.toLin_self, Fintype.sum_prod_type]
  simp only [slNRMatrix_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero,
    Module.Basis.tensorProduct_apply]
  rw [swapCoeff, swapCoeff]
  simp only [eq_comm (a := a)]

theorem isRMatrix_slNRMatrix : Module.End.IsRMatrix
    (Matrix.toLin ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N)))
      ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))) (slNRMatrix N s)) := by
  constructor
  · exact (IsUnit.of_mul_eq_one _ (slNRMatrix_mul_slNRMatrixInv s)).map
      (Matrix.toLinAlgEquiv ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))))
  · refine ((Pi.basisFun k (Fin N)).tensorProduct ((Pi.basisFun k (Fin N)).tensorProduct
      (Pi.basisFun k (Fin N)))).ext fun ⟨a, b, c⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply,
      LinearEquiv.conj_apply_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.assoc_symm_tmul, toLin_slNRMatrix, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add,
      map_smul, TensorProduct.assoc_tmul, smul_add]
    linear_combination (norm := module) yangBaxter_stay s a b c • (Pi.basisFun k (Fin N) a ⊗ₜ[k]
        (Pi.basisFun k (Fin N) b ⊗ₜ[k] Pi.basisFun k (Fin N) c)) +
      yangBaxter_swap_left s a b c • (Pi.basisFun k (Fin N) b ⊗ₜ[k]
        (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) c)) +
      yangBaxter_swap_right s a b c • (Pi.basisFun k (Fin N) a ⊗ₜ[k]
        (Pi.basisFun k (Fin N) c ⊗ₜ[k] Pi.basisFun k (Fin N) b))

/-- The oriented Turaev moves that keep the writhe keep the operators of type A. -/
theorem stackValue_slNTangleData_eq {w w' : List (List (TangleGenerator × Bool))}
    (h : OrientedTuraevMove w w')
    (hw : TangleData.diagramWrithe w = TangleData.diagramWrithe w') :
    stackValue (slNTangleData N s) w = stackValue (slNTangleData N s) w' := by
  induction h with
  | t0 S₁ S₂ => rw [stackValue_level, stackValue_level']
  | level S₁ S₂ => exact stackValue_level _ S₁ S₂
  | rev g hg =>
    refine stackValue_cons_congr _ (n := 2) ?_ ?_ fun t ht f => ?_
    · rcases hg with rfl | rfl <;> rfl
    · rcases hg with rfl | rfl <;> rfl
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
      rcases hg with rfl | rfl <;> simp only [stackValue, layerValue_pos_cons, layerValue_neg_cons]
  | t1 => simp [TangleData.diagramWrithe] at hw
  | t1' => simp [TangleData.diagramWrithe] at hw
  | t2 => exact stackValue_t2 s
  | t2' => exact stackValue_t2' s
  | t3 => exact stackValue_t3 s
  | t4 rev => exact stackValue_t4 s rev
  | t4' rev => exact stackValue_t4' s rev
  | t5 => exact stackValue_t5 s
  | t5' => exact stackValue_t5' s
  | t6 => exact stackValue_t6 s
  | t6' => exact stackValue_t6' s
  | pad a b u v h ih =>
    obtain ⟨h1, h2⟩ := ne_nil_of_orientedTuraevMove h
    rw [diagramWrithe_append, diagramWrithe_append, diagramWrithe_append, diagramWrithe_append,
      diagramWrithe_pad, diagramWrithe_pad, add_left_inj, add_right_inj] at hw
    funext t f
    simp only [stackValue_append, stackValue_pad_congr _ h1 h2 (ih hw)]

/-- Two opposite curls, one after the other on the right of an upward strand, cancel. -/
theorem stackValue_posCurl_negCurl : stackValue (slNTangleData N s)
    [[(id, false), (max, false)], [(pos, false), (id, true)], [(id, false), (min, true)],
      [(id, false), (max, false)], [(neg, false), (id, true)], [(id, false), (min, true)]] =
    stackValue (slNTangleData N s) [[(id, false)]] := by
  refine stackValue_cons_congr _ (n := 1) rfl rfl fun t ht f => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ht
  have h : (N : ℤ) ^ 2 - 1 + (1 - (N : ℤ) ^ 2) = 0 := by ring
  refine (stackValue_append (slNTangleData N s)
    [[(id, false), (max, false)], [(pos, false), (id, true)], [(id, false), (min, true)]]
    [[(id, false), (max, false)], [(neg, false), (id, true)], [(id, false), (min, true)]]
    [a] f).trans ?_
  rw [stackValue_posCurl, stackValue_negCurl, ← mul_assoc, ← Units.val_mul, ← zpow_add, h,
    zpow_zero, Units.val_one, one_mul]
  simp only [stackValue, layerValue_id_cons, layerValue_nil, if_true]

/-- The matrices of the standard representation of the quantum group of type A give an invariant of
framed oriented tangles. -/
theorem isConsistent_slNTangleData (N : ℕ) : (slNTangleData N s).IsConsistent := by
  refine ⟨slNRMatrix_mul_slNRMatrixInv s, slNRMatrixInv_mul_slNRMatrix s, isRMatrix_slNRMatrix s,
    fun w w' h hw => ?_, ?_⟩
  · funext t b
    simp only [stackEntry_eq_stackValue, stackValue_slNTangleData_eq s h hw]
  · funext t b
    simp only [stackEntry_eq_stackValue, stackValue_posCurl_negCurl]

/-- The circles drawn in the two directions have the same value. -/
theorem stackEntry_circle (N : ℕ) :
    (slNTangleData N s).stackEntry [[(max, false)], [(min, true)]] [] [] =
      (slNTangleData N s).stackEntry [[(max, true)], [(min, false)]] [] [] := by
  simp only [stackEntry_eq_stackValue, stackValue, layerValue_max_false_cons,
    layerValue_max_true_cons, layerValue_min_false_cons, layerValue_min_true_cons, layerValue_nil,
    if_true, mul_one]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  rw [Fin.revPerm_apply, maxWeight, minWeight, Fin.val_rev]
  congr 2
  push_cast [Nat.cast_sub i.2]
  ring

theorem sl2TangleData_eq : sl2TangleData s = slNTangleData 2 s := by
  simp only [sl2TangleData, slNTangleData, TangleData.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial, ?_, trivial⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [sl2RMatrix, slNRMatrix]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [sl2RMatrixInv, slNRMatrixInv]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- The matrices of the standard representation of the quantum group of `sl₂` give an invariant of
framed oriented tangles. -/
theorem isConsistent_sl2TangleData : (sl2TangleData s).IsConsistent :=
  sl2TangleData_eq s ▸ isConsistent_slNTangleData s 2

end ComplementaryLemmas.ReshetikhinTuraev
