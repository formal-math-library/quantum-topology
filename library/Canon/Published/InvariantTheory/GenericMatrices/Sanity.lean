/-
Tests for generic matrices and the values of words at them.
-/
import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.Published.InvariantTheory.GenericMatrices
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for generic matrices

* The variables of the generic matrices take all values: a family of matrices `M i` over a
  commutative algebra is the image of the family `A_i` under exactly one homomorphism, and this
  homomorphism sends the value of a word at the generic matrices to its value at the `M i`.
* Values: the empty word, one letter, a word of two letters, and its trace.
* Generic matrices of size at least two do not commute, those of size one do.
* A single generic matrix is Mathlib's `Matrix.mvPolynomialX`, with the variables renamed.
-/

namespace Published.InvariantTheory

namespace GenericMatricesSanity

open MvPolynomial

variable {I n R : Type*} [CommSemiring R]

/-- Value. The entry of the generic matrix of `i` at `(j, k)` is the variable `x^i_{jk}`. -/
theorem genericMatrix_apply (i : I) (j k : n) : genericMatrix n R i j k = X (i, j, k) :=
  rfl

/-- Property. Every family of matrices over a commutative algebra is the image of the generic
matrices under exactly one homomorphism. -/
theorem existsUnique_map_genericMatrix {S : Type*} [CommSemiring S] [Algebra R S]
    (M : I → Matrix n n S) :
    ∃! f : MvPolynomial (I × n × n) R →ₐ[R] S, ∀ i, (genericMatrix n R i).map f = M i := by
  refine ⟨aeval fun x => M x.1 x.2.1 x.2.2, fun i => ?_, fun f hf => ?_⟩
  · ext j k
    simp [genericMatrix]
  · refine algHom_ext fun x => ?_
    rw [aeval_X, ← hf x.1]
    rfl

/-- Property. Giving values to the variables sends the value of a word at the generic matrices to
its value at the matrices obtained. -/
theorem wordMatrix_map [Fintype n] [DecidableEq n] {S : Type*} [CommSemiring S]
    (f : MvPolynomial (I × n × n) R →+* S) (w : List I) :
    (wordMatrix n R (FreeMonoid.ofList w)).map f =
      (w.map fun i => (genericMatrix n R i).map f).prod := by
  rw [wordMatrix, FreeMonoid.lift_ofList]
  exact (map_list_prod f.mapMatrix _).trans (by rw [List.map_map]; rfl)

/-- Value. The empty word has the identity matrix as its value. -/
theorem wordMatrix_one [Fintype n] [DecidableEq n] :
    wordMatrix n R (1 : FreeMonoid I) = 1 :=
  map_one _

/-- Value. A letter has its generic matrix as its value. -/
theorem wordMatrix_of [Fintype n] [DecidableEq n] (i : I) :
    wordMatrix n R (FreeMonoid.of i) = genericMatrix n R i :=
  FreeMonoid.lift_eval_of _ i

/-- Value. The word `i i'` has the product `A_i A_{i'}`, in this order, as its value. -/
theorem wordMatrix_two_letters [Fintype n] [DecidableEq n] (i i' : I) (j k : n) :
    wordMatrix n R (FreeMonoid.of i * FreeMonoid.of i') j k =
      ∑ l, X (i, j, l) * X (i', l, k) := by
  rw [map_mul, wordMatrix_of, wordMatrix_of, Matrix.mul_apply]
  rfl

/-- Property. Words that differ by a cyclic permutation have values with the same trace. -/
theorem trace_wordMatrix_mul_comm [Fintype n] [DecidableEq n] (v w : FreeMonoid I) :
    (wordMatrix n R (v * w)).trace = (wordMatrix n R (w * v)).trace := by
  rw [map_mul, map_mul, Matrix.trace_mul_comm]

/-- Non-example. Two different generic matrices of size two do not commute. -/
theorem wordMatrix_not_comm [Nontrivial R] {i i' : I} (h : i ≠ i') :
    wordMatrix (Fin 2) R (FreeMonoid.of i * FreeMonoid.of i') ≠
      wordMatrix (Fin 2) R (FreeMonoid.of i' * FreeMonoid.of i) := by
  classical
  intro he
  have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (MvPolynomial (I × Fin 2 × Fin 2) R) =>
    aeval (fun x : I × Fin 2 × Fin 2 => (if x.1 = i then !![0, 1; 0, 0] x.2.1 x.2.2 else
      !![0, 0; 1, 0] x.2.1 x.2.2 : R)) (A 0 0)) he
  simp only [wordMatrix_two_letters, Fin.sum_univ_two, map_add, map_mul, aeval_X] at h0
  simp [h.symm] at h0

/-- Property. Generic matrices of size one commute. -/
theorem wordMatrix_comm_of_unique [Unique n] [DecidableEq n] (v w : FreeMonoid I) :
    wordMatrix n R (v * w) = wordMatrix n R (w * v) := by
  ext j k
  rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
    Fintype.sum_unique, mul_comm, Unique.eq_default j, Unique.eq_default k]

/-- Property. A generic matrix is the matrix `Matrix.mvPolynomialX` of independent variables, with
the variables renamed. -/
theorem genericMatrix_eq_map_mvPolynomialX (i : I) :
    genericMatrix n R i = (Matrix.mvPolynomialX n n R).map (rename (Prod.mk i)) := by
  ext j k
  simp [genericMatrix]

/-- Property. For the index set `Fin d` these are the matrices `TraceAlgebra.genericMatrix`. -/
theorem genericMatrix_eq_traceAlgebra {S : Type*} [CommRing S] (d : ℕ) (i : I) :
    genericMatrix (Fin d) S i = TraceAlgebra.genericMatrix S I d i :=
  rfl

/-- Property. The homomorphism `TraceAlgebra.matrixRep` from the algebra of words and traces to
matrices sends a word to its value at the generic matrices. -/
theorem matrixRep_word {S : Type*} [CommRing S] (d : ℕ) (w : List I) :
    TraceAlgebra.matrixRep S I d (w.map (FreeAlgebra.ι _)).prod =
      wordMatrix (Fin d) S (FreeMonoid.ofList w) := by
  rw [map_list_prod, List.map_map, wordMatrix, FreeMonoid.lift_ofList]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact @FreeAlgebra.lift_ι_apply _ _ _ _ _ (_) _ _

end GenericMatricesSanity

end Published.InvariantTheory
