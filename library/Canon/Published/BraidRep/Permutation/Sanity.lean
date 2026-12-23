import Canon.Published.BraidRep.Permutation
import Canon.Braid.Pure
import Canon.Burau.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the permutation representation of the braid group

A braid sends the basis vector with index `j` to the basis vector with index `π j`, for its
permutation `π`; the generators exchange two neighbouring basis vectors. The representation is the
Burau representation at `t = 1`. Its kernel is the pure braid group, so the square of a generator
acts trivially though it is not trivial. The vectors with equal coordinates are fixed, the sum of
the coordinates is kept, and the trace counts the fixed points of the permutation. For three strands
the braids `σ 0 * σ 1` and `σ 1 * σ 0` act in two different ways.
-/

namespace Published.BraidRep

namespace PermutationSanity

open Braid Braid.BraidGroup

variable {k : Type*} [CommSemiring k] {n : ℕ}

/-- A braid sends the basis vector with index `j` to the one with index `π j`. -/
theorem permutationRep_single (β : BraidGroup n) (j : Fin n) (a : k) :
    permutationRep k n β (Pi.single j a) = Pi.single (toPerm n β j) a := by
  funext i
  change (Pi.single j a : Fin n → k) (toPerm n β⁻¹ i) = _
  simp only [map_inv, Pi.single_apply, Equiv.Perm.inv_eq_iff_eq]

/-- The generator `σ i` exchanges the coordinates `i` and `i + 1` and keeps the others. -/
theorem permutationRep_σ (i : Fin (n - 1)) (v : Fin n → k) :
    permutationRep k n (σ i) v = v ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  change v ∘ toPerm n (σ i)⁻¹ = _
  rw [map_inv, toPerm, lift_σ, adjSwap, Equiv.swap_inv]

/-- On three strands the braid `σ 0 * σ 1` sends `(a, b, c)` to `(c, a, b)`. -/
theorem permutationRep_three (a b c : ℂ) :
    permutationRep ℂ 3 (σ 0 * σ 1) ![a, b, c] = ![c, a, b] := by
  rw [map_mul, Module.End.mul_apply, permutationRep_σ, permutationRep_σ]
  funext i
  fin_cases i <;> rfl

/-- On three strands the braid `σ 1 * σ 0` sends `(a, b, c)` to `(b, c, a)`. -/
theorem permutationRep_three' (a b c : ℂ) :
    permutationRep ℂ 3 (σ 1 * σ 0) ![a, b, c] = ![b, c, a] := by
  rw [map_mul, Module.End.mul_apply, permutationRep_σ, permutationRep_σ]
  funext i
  fin_cases i <;> rfl

/-- The permutation representation is the Burau representation at `t = 1`. -/
theorem toMatrix'_permutationRep (β : BraidGroup n) :
    LinearMap.toMatrix' (permutationRep ℤ n β) =
      (Burau.burau n β).val.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) := by
  have h : (LinearMap.toMatrixAlgEquiv' (R := ℤ) (n := Fin n)).toMonoidHom.comp
        (permutationRep ℤ n) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)).mapMatrix.toMonoidHom.comp
        (Units.coeHom _)).comp (Burau.burau n) := by
    refine MonoidHom.eq_of_eqOn_dense (closure_range_σ n) ?_
    rintro _ ⟨i, rfl⟩
    ext a b
    change (permutationRep ℤ n (σ i)) (Pi.single b 1) a =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) ((Burau.burau n (σ i)).val a b)
    rw [permutationRep_single, Burau.burau, lift_σ, toPerm, lift_σ, adjSwap, IsUnit.unit_spec,
      Pi.single_apply, Equiv.swap_apply_def]
    simp only [Burau.generatorMatrix, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  exact DFunLike.congr_fun h β

/-- The braids that act trivially are the pure braids. -/
theorem permutationRep_eq_one_iff [Nontrivial k] (β : BraidGroup n) :
    permutationRep k n β = 1 ↔ β ∈ PureBraidGroup n := by
  refine ⟨fun h => MonoidHom.mem_ker.2 (Equiv.ext fun j => ?_), fun h => ?_⟩
  · have h1 := congrFun (permutationRep_single β j (1 : k)) j
    rw [h, Module.End.one_apply, Pi.single_eq_same, Pi.single_apply] at h1
    by_contra hj
    rw [if_neg fun e => hj e.symm] at h1
    exact one_ne_zero h1
  · refine LinearMap.ext fun v => ?_
    change v ∘ toPerm n β⁻¹ = v
    rw [map_inv, MonoidHom.mem_ker.1 h]
    rfl

/-- The vectors with equal coordinates are fixed. -/
theorem permutationRep_const (β : BraidGroup n) (a : k) :
    permutationRep k n β (fun _ => a) = fun _ => a :=
  rfl

/-- The sum of the coordinates is kept. -/
theorem sum_permutationRep (β : BraidGroup n) (v : Fin n → k) :
    ∑ i, permutationRep k n β v i = ∑ i, v i :=
  Equiv.sum_comp (toPerm n β⁻¹) v

/-- The trace of a braid is the number of strands that end at the place where they start. -/
theorem trace_permutationRep (β : BraidGroup n) :
    LinearMap.trace ℂ _ (permutationRep ℂ n β) =
      (Finset.univ.filter fun j => toPerm n β j = j).card := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), Matrix.trace,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    permutationRep_single, Pi.single_apply]
  simp only [eq_comm, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end PermutationSanity

end Published.BraidRep
