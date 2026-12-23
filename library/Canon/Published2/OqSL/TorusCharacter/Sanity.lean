import Canon.Published2.OqSL.TorusCharacter
import Canon.VerlindeSL.Category

/-!
# Tests for the torus characters of `O_q(SL_n)`

The torus characters form a group isomorphic to that of the diagonal matrices, and for `q ^ 2 ≠ 1`
there are no other characters with values in a field.
-/

namespace Published2.OqSL.TorusCharacterSanity

open scoped TensorProduct

open QuantumGroup.OqSL (x)

section Ring

variable {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}

/-- The values on the generators. -/
theorem torusCharacter_x (d : Fin n → R) (hd : ∏ i, d i = 1) (i j : Fin n) :
    torusCharacter q d hd (x i j) = if i = j then d i else 0 :=
  QuantumGroup.OqSL.lift_x _ _ i j

/-- The quantum minor with the rows and columns `e 0, …, e (k - 1)` goes to the product of their
diagonal entries. -/
theorem torusCharacter_minor (d : Fin n → R) (hd : ∏ i, d i = 1) {k : ℕ} (e : Fin k ↪ Fin n) :
    torusCharacter q d hd (QuantumGroup.qdet q fun i j => x (e i) (e j)) = ∏ i, d (e i) := by
  rw [QuantumGroup.map_qdet]
  simp only [torusCharacter_x, e.injective.eq_iff]
  exact (QuantumGroup.qdet_diagonal q fun i => d (e i)).trans List.prod_ofFn

/-- The character of the identity matrix is the counit. -/
theorem torusCharacter_one :
    torusCharacter q (fun _ : Fin n => (1 : R)) Finset.prod_const_one =
      Bialgebra.counitAlgHom R (QuantumGroup.OqSL R q n).1 := by
  refine QuantumGroup.OqSL.hom_ext fun i j => ?_
  rw [torusCharacter_x]
  exact (QuantumGroup.OqSL.coalgebra_counit_x i j).symm

/-- The product of diagonal matrices corresponds to the product of characters. -/
theorem torusCharacter_mul (d e : Fin n → R) (hd : ∏ i, d i = 1) (he : ∏ i, e i = 1)
    (a : (QuantumGroup.OqSL R q n).1) :
    torusCharacter q (fun i => d i * e i) (by rw [Finset.prod_mul_distrib, hd, he, one_mul]) a =
      LinearMap.mul' R R (TensorProduct.map (torusCharacter q d hd).toLinearMap
        (torusCharacter q e he).toLinearMap (Coalgebra.comul a)) := by
  refine DFunLike.congr_fun (g := ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map
    (torusCharacter q d hd) (torusCharacter q e he))).comp (Bialgebra.comulAlgHom R _))
      (QuantumGroup.OqSL.hom_ext fun i j => ?_) a
  rw [torusCharacter_x, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    QuantumGroup.OqSL.coalgebra_comul_x, map_sum]
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, torusCharacter_x]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

end Ring

/-- The point `K_{2ρ}` of the quantum group is a torus character. -/
theorem pivot_eq (q : ℂˣ) (n : ℕ) : VerlindeSL.pivot q n =
    torusCharacter q (VerlindeSL.pivotWeight q n)
      (List.prod_ofFn.symm.trans (VerlindeSL.prod_pivotWeight q n)) :=
  rfl

/-- For `q ^ 2 ≠ 1` every character with values in a field is a torus character. -/
theorem exists_eq_torusCharacter {K : Type*} [Field K] {q : Kˣ} (hq : q ^ 2 ≠ 1) {n : ℕ}
    (f : (QuantumGroup.OqSL K q n).1 →ₐ[K] K) : ∃ d hd, f = torusCharacter q d hd := by
  have hM := (QuantumGroup.OqSL.isQMatrix_x (R := K) (q := q) (n := n)).map f
  have hdet := (QuantumGroup.map_qdet f q _).symm.trans
    ((congrArg f QuantumGroup.OqSL.qdet_x).trans (map_one f))
  have hq1 : (q : K) ≠ 1 := fun h => hq (by rw [Units.val_eq_one.1 h, one_pow])
  have hq2 : (↑q⁻¹ : K) - q ≠ 0 := fun h => hq <| by
    rw [sq, mul_eq_one_iff_eq_inv]
    exact Units.ext (sub_eq_zero.1 h).symm
  have anti {i j a b : Fin n} (hij : i < j) (hab : a < b) : f (x i b) * f (x j a) = 0 := by
    have h := hM.diag hij hab
    rw [mul_comm (f (x j b)), left_eq_add, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hq2
  have h0 (i : Fin n) : f (x i i) ≠ 0 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hdet.trans_ne one_ne_zero)
    rw [List.prod_ofFn] at hσ
    have h (i : Fin n) : f (x (σ i) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hσ) i (Finset.mem_univ i)
    have hm : StrictMono σ := fun i j hij =>
      (σ.injective.ne hij.ne).lt_or_gt.resolve_right fun hs =>
        mul_ne_zero (h j) (h i) (anti hs hij)
    have h' := h i
    rwa [show σ i = i from congrArg (fun e : Fin n ≃o Fin n => e i) (Subsingleton.elim
      (hm.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl _))] at h'
  have h1 (i j : Fin n) (h : i ≠ j) : f (x i j) = 0 := by
    have key : (1 - (q : K)) * (f (x i j) * f (x i i)) = 0 := by
      rcases h.lt_or_gt with h | h
      all_goals
        have := hM.row i h
        rw [smul_eq_mul] at this
        linear_combination this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left
      (sub_ne_zero.2 hq1.symm))).resolve_right (h0 i)
  have h2 : (fun i j => f (x i j)) = fun i j => if i = j then f (x i i) else 0 := by
    funext i j
    split_ifs with h
    · rw [h]
    · exact h1 i j h
  rw [h2, QuantumGroup.qdet_diagonal] at hdet
  refine ⟨fun i => f (x i i), List.prod_ofFn.symm.trans hdet,
    QuantumGroup.OqSL.hom_ext fun i j => ?_⟩
  rw [torusCharacter_x]
  exact congrFun (congrFun h2 i) j

end Published2.OqSL.TorusCharacterSanity
