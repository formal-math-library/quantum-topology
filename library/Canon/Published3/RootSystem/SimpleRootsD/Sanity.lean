/-
Tests for the simple roots of type D.
-/
import Canon.Published3.RootSystem.SimpleRootsD
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.FiniteTypeExamples

/-!
# Tests for the simple roots of type `D`

* Values: the four simple roots of type `D₄`.
* Their scalar products are the entries of the Cartan matrix of type `D_n`, so that they are
  linearly independent.
* The positive roots `ε_a - ε_b` and `ε_a + ε_b`, `a < b`, are sums of simple roots.
-/

namespace Published3.SimpleRootDSanity

open QuantumGroup.CartanDatum

open scoped InnerProductSpace

variable {m : ℕ}

/-- The coordinates of the simple roots, as in the table of the Cartan data of finite type. -/
theorem simpleRootD_apply (i a : Fin (m + 2)) :
    simpleRootD m i a = FiniteTypes.coordD (m + 2) a i := by
  induction i using Fin.lastCases with
  | last => simp [simpleRootD, FiniteTypes.coordD, FiniteTypes.stdVec, Fin.ext_iff]
  | cast i =>
    simp [simpleRootD, FiniteTypes.coordD, FiniteTypes.stdVec, Fin.ext_iff, i.isLt.ne]

/-- The simple roots of type `D₄`. -/
theorem simpleRootD_four :
    simpleRootD 2 0 = !₂[1, -1, 0, 0] ∧ simpleRootD 2 1 = !₂[0, 1, -1, 0] ∧
      simpleRootD 2 2 = !₂[0, 0, 1, -1] ∧ simpleRootD 2 3 = !₂[0, 0, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a <;> rw [simpleRootD_apply] <;> fin_cases a <;>
    simp [FiniteTypes.coordD, FiniteTypes.stdVec]

/-- The scalar products of the simple roots are the entries of the Cartan matrix. -/
theorem inner_simpleRootD (i j : Fin (m + 2)) :
    ⟪simpleRootD m i, simpleRootD m j⟫_ℝ = CartanMatrix.D (m + 2) i j := by
  rw [FiniteTypes.coordD_form]
  simp [PiLp.inner_apply, simpleRootD_apply, mul_comm]

/-- The simple roots are linearly independent. -/
theorem linearIndependent_simpleRootD : LinearIndependent ℝ (simpleRootD m) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun ?_
  have hdet : ((CartanMatrix.D (m + 2)).map fun x => (x : ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 (FiniteTypes.isFiniteType_typeD m).det_cartan_pos.ne'
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => ?_)
  have h := congrArg (fun x => ⟪simpleRootD m j, x⟫_ℝ) hc
  simpa [inner_sum, inner_smul_right, inner_simpleRootD, Matrix.mulVec, dotProduct, mul_comm]
    using h

/-- The roots `ε_a - ε_b` with `a ≤ b` are sums of simple roots. -/
theorem single_sub_single_mem {a b : Fin (m + 2)} (h : a ≤ b) :
    EuclideanSpace.single a 1 - EuclideanSpace.single b 1 ∈
      AddSubmonoid.closure (Set.range (simpleRootD m)) := by
  induction b using Fin.induction with
  | zero => simp [Fin.le_zero_iff.1 h]
  | succ b ih =>
    rcases h.eq_or_lt with rfl | h
    · simp
    · have h1 := add_mem (ih (Fin.le_castSucc_iff.2 h))
        (AddSubmonoid.subset_closure (Set.mem_range_self b.castSucc))
      simpa [simpleRootD] using h1

/-- The roots `ε_a + ε_b` with `a < b` are sums of simple roots. -/
theorem single_add_single_mem {a b : Fin (m + 2)} (h : a < b) :
    EuclideanSpace.single a 1 + EuclideanSpace.single b 1 ∈
      AddSubmonoid.closure (Set.range (simpleRootD m)) := by
  have h1 := add_mem (add_mem
    (single_sub_single_mem
      (Fin.le_castSucc_iff.2 (h.trans_le b.le_last) : a ≤ (Fin.last m).castSucc))
    (single_sub_single_mem b.le_last))
    (AddSubmonoid.subset_closure (Set.mem_range_self (Fin.last (m + 1))))
  convert h1 using 1
  simp only [simpleRootD, Fin.lastCases_last]
  abel

end Published3.SimpleRootDSanity
