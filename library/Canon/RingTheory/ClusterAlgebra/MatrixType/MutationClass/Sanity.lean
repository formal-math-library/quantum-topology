import Canon.RingTheory.ClusterAlgebra.MatrixType.MutationClass
import Mathlib.Tactic.FinCases

namespace ClusterAlgebra.MatrixTypeMutationClassSanity

open Matrix

/-- The type `D₄`. -/
abbrev tD4 : List CartanMatrix.ClusterDynkinType := [.D 4 le_rfl]

/-- The oriented `4`-cycle `0 → 1 → 2 → 3 → 0`. -/
def cyc4 : Matrix (Fin 4) (Fin 4) ℤ := cycleExchangeMatrix fun _ : Fin 4 => 1

/-- The mutation of `cyc4` at `0`: arrows `1 → 0 → 3`, `1 → 2 → 3 → 1`. -/
def cyc4μ0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, 0, 1; 1, 0, 1, -1; 0, -1, 0, 1; -1, 1, -1, 0]

/-- The mutation of `cyc4μ0` at `3`: arrows `3 → 0`, `1 → 3`, `3 → 2`, a `D₄` with centre `3`. -/
def d4Star : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 0, 1; 0, 0, 0, -1; 1, -1, 1, 0]

/-- The relabelling sending the centre `3` of `d4Star` to the centre `1` of Mathlib's `D₄`. -/
def d4Relabel : Fin 4 ≃ Fin 4 := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

/-- The sum of all entries of a square matrix does not change under simultaneous relabelling. -/
theorem sum_sum_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℤ) :
    ∑ x, ∑ y, reindex e e M x y = ∑ i, ∑ j, M i j := by
  simp only [reindex_apply, submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun i => ∑ y, M i (e.symm y))]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e.symm (fun j => M i j)

/-- Test (FST Lemma 6.8 at `n = 4`): the oriented `4`-cycle has cluster type `D₄`; two mutations,
at `0` and then at `3`, give an orientation of `D₄`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem cycle4_hasClusterType_D4 : cyc4.HasClusterType tD4 := by
  refine ⟨d4Star, Equiv.refl _, ?_, fun i j => by fin_cases i <;> fin_cases j <;> decide,
    d4Relabel.trans (@Equiv.uniqueSigma _
      (fun k : Fin tD4.length => Fin (tD4.get k).cartanMatrix.1) Fin.instUnique).symm,
    by decide⟩
  rw [reindex_refl_refl]
  exact Relation.ReflTransGen.tail (b := cyc4μ0) (Relation.ReflTransGen.single ⟨0, by decide⟩)
    ⟨3, by decide⟩

/-- Non-instance of the base step: the oriented `4`-cycle is not itself of Cartan type `D₄` (the
entries of its `A(B)` sum to `0`, those of the Cartan matrix of `D₄` to `2`).
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem cycle4_not_isOfCartanType_D4 : ¬ cyc4.IsOfCartanType tD4 := by
  rintro ⟨-, e, he⟩
  have h := sum_sum_reindex e cyc4.cartanCounterpart
  rw [he] at h
  revert h
  decide

/-- The base step implies the cluster type: a matrix of Cartan type `T` has cluster type `T`
(no mutation, no relabelling).
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem hasClusterType_of_isOfCartanType {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    {T : List CartanMatrix.ClusterDynkinType} (h : B.IsOfCartanType T) : B.HasClusterType T :=
  ⟨B, Equiv.refl _, by rw [reindex_refl_refl], h⟩

end ClusterAlgebra.MatrixTypeMutationClassSanity
