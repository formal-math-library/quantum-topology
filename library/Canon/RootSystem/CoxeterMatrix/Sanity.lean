/-
Tests for the Coxeter matrix of a Cartan datum.
-/
import Canon.RootSystem.CoxeterMatrix
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Coxeter.BraidRelation
import Canon.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Tactic.FinCases

/-!
# Tests for the Coxeter matrix of a Cartan datum

The values in types `A_n`, `B₂`, `G₂` and `A₁⁽¹⁾`, the comparison with Mathlib's matrix of type
`A_n`, the case of orthogonal roots, the braid relations of the simple reflections of the root
lattice, and the failure of these relations at a shorter length.
-/

namespace QuantumGroup

namespace CartanDatum

/-- In types `B₂`, `G₂` and `A₁⁽¹⁾` the off-diagonal entry is `4`, `6` and `∞`, the entry `0`. -/
theorem coxeterMatrix_rank_two :
    typeB2.coxeterMatrix 0 1 = 4 ∧ typeB2.coxeterMatrix 1 0 = 4 ∧
      typeG2.coxeterMatrix 0 1 = 6 ∧ typeG2.coxeterMatrix 1 0 = 6 ∧
      affineA1.coxeterMatrix 0 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- In type `A₂` the off-diagonal entry is `3`, in type `A₃` the end nodes have `2`. -/
theorem coxeterMatrix_typeA_values :
    (typeA 2).coxeterMatrix 0 1 = 3 ∧ (typeA 3).coxeterMatrix 0 2 = 2 ∧
      (typeA 3).coxeterMatrix 1 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- In type `A_n` it is Mathlib's Coxeter matrix of type `A_n`, for `n` up to `5`. -/
theorem coxeterMatrix_typeA_eq :
    (∀ i j, (typeA 2).coxeterMatrix i j = CoxeterMatrix.A 2 i j) ∧
      (∀ i j, (typeA 3).coxeterMatrix i j = CoxeterMatrix.A 3 i j) ∧
      ∀ i j, (typeA 5).coxeterMatrix i j = CoxeterMatrix.A 5 i j := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- Two distinct simple reflections commute, `m i j = 2`, exactly when `a i j = 0`. -/
theorem coxeterMatrix_eq_two_iff {i j : I} (h : i ≠ j) :
    C.coxeterMatrix i j = 2 ↔ C.cartan i j = 0 := by
  have hs := C.symm i j
  constructor
  · intro h2
    by_cases h0 : C.cartan i j * C.cartan j i = 0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · rw [h1, mul_zero, mul_eq_zero] at hs
        exact hs.resolve_left (Int.natCast_ne_zero.2 (C.d_pos i).ne')
    · simp only [coxeterMatrix, Matrix.of_apply, if_neg h, if_neg h0] at h2
      split_ifs at h2 <;> omega
  · intro h1
    simp [coxeterMatrix, h, h1]

/-- The values for a product `a i j * a j i` of `0`, `1`, `2`, `3` and `≥ 4`. -/
theorem coxeterMatrix_apply_of_mul {i j : I} (h : i ≠ j) :
    (C.cartan i j * C.cartan j i = 1 → C.coxeterMatrix i j = 3) ∧
      (C.cartan i j * C.cartan j i = 2 → C.coxeterMatrix i j = 4) ∧
      (C.cartan i j * C.cartan j i = 3 → C.coxeterMatrix i j = 6) ∧
      (4 ≤ C.cartan i j * C.cartan j i → C.coxeterMatrix i j = 0) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    simp only [coxeterMatrix, Matrix.of_apply, if_neg h] <;> split_ifs <;> omega

/-- The simple reflections of the root lattice of `G₂` satisfy the relation of six factors, and
not the one of three factors. -/
theorem rootLatticeReflection_typeG2 :
    typeG2.wordProd (CoxeterMatrix.alternatingWordFrom 0 1 (typeG2.coxeterMatrix 0 1)) =
        typeG2.wordProd (CoxeterMatrix.alternatingWordFrom 1 0 (typeG2.coxeterMatrix 0 1)) ∧
      typeG2.wordProd [0, 1, 0] ≠ typeG2.wordProd [1, 0, 1] := by
  constructor
  · rw [show typeG2.coxeterMatrix 0 1 = 6 by decide]
    refine Finsupp.addHom_ext fun a n => ?_
    ext b
    fin_cases a <;> fin_cases b <;>
      simp [wordProd, CoxeterMatrix.alternatingWordFrom, rootLatticeReflection, simpleCoroot,
        typeG2, CartanMatrix.G₂, -Finsupp.single_neg] <;> ring
  · intro h
    have h1 := congrArg (fun f : (Fin 2 →₀ ℤ) →+ (Fin 2 →₀ ℤ) => f (Finsupp.single 0 1) 0) h
    simp [wordProd, rootLatticeReflection, simpleCoroot, typeG2, CartanMatrix.G₂,
      -Finsupp.single_neg] at h1

/-- The simple reflections of the root lattice of `B₂` satisfy the relation of four factors. -/
theorem rootLatticeReflection_typeB2 :
    typeB2.wordProd (CoxeterMatrix.alternatingWordFrom 0 1 (typeB2.coxeterMatrix 0 1)) =
        typeB2.wordProd (CoxeterMatrix.alternatingWordFrom 1 0 (typeB2.coxeterMatrix 0 1)) := by
  rw [show typeB2.coxeterMatrix 0 1 = 4 by decide]
  refine Finsupp.addHom_ext fun a n => ?_
  ext b
  fin_cases a <;> fin_cases b <;>
    simp [wordProd, CoxeterMatrix.alternatingWordFrom, rootLatticeReflection, simpleCoroot,
      typeB2, CartanMatrix.B, -Finsupp.single_neg] <;> ring

end CartanDatum

end QuantumGroup
