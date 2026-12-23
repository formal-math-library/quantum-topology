import Canon.Other.Proofs.TQFT.UniversalConstruction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor products of universal constructions

Over a field the products of two tests separate the tensor product of two universal
constructions.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.universalSpace

universe u v w v' w'

variable {k : Type u} [Field k] {A : Type v} {B : Type w} {A' : Type v'} {B' : Type w'}
  {Z : A → B → k} {Z' : A' → B' → k}

/-- An element of the tensor product of two universal constructions on which all products of a
test of the first and a test of the second vanish is zero. -/
theorem tensor_eq_zero {t : universalSpace Z ⊗[k] universalSpace Z'}
    (h : ∀ a a', TensorProduct.lid k k
      (TensorProduct.map (evaluate a) (evaluate a') t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k (universalSpace Z)
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := universalSpace Z') b
  have key : ∀ a' i, evaluate a' (e t i) = 0 := by
    intro a'
    have hz : (e t).sum (fun i c => evaluate a' c • b i) = 0 := by
      refine ext_evaluate fun a => ?_
      rw [map_zero, ← h a a']
      conv_rhs => rw [← e.symm_apply_apply t]
      simp only [e, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum,
        TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro i
    by_cases hi : i ∈ (e t).support
    · exact linearIndependent_iff'.1 b.linearIndependent _ _ hz i hi
    · rw [Finsupp.notMem_support_iff.1 hi, map_zero]
  refine e.injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  exact ext_evaluate fun a' => (key a' i).trans (map_zero _).symm

end Canon.universalSpace
