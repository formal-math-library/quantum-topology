import Canon.Published.CompactQuantumGroup.EndAlgebra
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.Woronowicz
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Tests of the endomorphism algebra of a corepresentation matrix

For a unitary corepresentation it is the official space of intertwiners, and `v` is irreducible when
it consists of the multiples of the identity.  It is computed for the permutation representation of
the symmetric group.
-/

namespace Published.CompactQuantumGroup.EndAlgebraSanity

open Polynomial

universe u

section Algebra

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

theorem mem_endAlgebra_iff {v : Matrix ι ι A} {T : Matrix ι ι ℂ} :
    T ∈ endAlgebra v ↔ T.map (algebraMap ℂ A) * v = v * T.map (algebraMap ℂ A) := by
  rw [endAlgebra, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact eq_comm

/-- Every matrix is an endomorphism of a sum of trivial corepresentations. -/
theorem endAlgebra_one : endAlgebra (1 : Matrix ι ι A) = ⊤ :=
  eq_top_iff.2 fun T _ => mem_endAlgebra_iff.2 (by rw [mul_one, one_mul])

/-- The endomorphisms of a unitary matrix are closed under the adjoint. -/
theorem conjTranspose_mem {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {v : Matrix ι ι A} (hv : v ∈ unitary (Matrix ι ι A)) {T : Matrix ι ι ℂ}
    (hT : T ∈ endAlgebra v) : T.conjTranspose ∈ endAlgebra v := by
  rw [mem_endAlgebra_iff] at *
  have h : T.conjTranspose.map (algebraMap ℂ A) = star (T.map (algebraMap ℂ A)) := by
    ext i j
    exact algebraMap_star_comm _
  have h' := congrArg star hT
  rw [star_mul, star_mul] at h'
  rw [h]
  calc star (T.map (algebraMap ℂ A)) * v
      = v * (star v * star (T.map (algebraMap ℂ A))) * v := by
        rw [← mul_assoc v, Unitary.mul_star_self_of_mem hv, one_mul]
    _ = v * star (T.map (algebraMap ℂ A)) := by
        rw [h', mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem hv, mul_one]

end Algebra

/-- For a unitary corepresentation these are its intertwiners with itself. -/
theorem toSubmodule_endAlgebra {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} (V : UnitaryCorep G) :
    Subalgebra.toSubmodule (endAlgebra V.mat) = UnitaryCorep.intertwiners V V :=
  Submodule.ext fun _ => mem_endAlgebra_iff

/-- A corepresentation matrix is irreducible when it is not empty and has only the scalars as
endomorphisms. -/
theorem isIrreducibleMatrix_iff {A : Type u} [CStarAlgebra A] {m : ℕ}
    (v : Matrix (Fin m) (Fin m) A) :
    CompactMatrixQuantumGroup.IsIrreducibleMatrix v ↔ 0 < m ∧ endAlgebra v = ⊥ := by
  refine and_congr_right fun _ => ?_
  rw [eq_bot_iff]
  refine forall_congr' fun T => imp_congr mem_endAlgebra_iff.symm ?_
  rw [Algebra.mem_bot]
  exact exists_congr fun c => by rw [Algebra.algebraMap_eq_smul_one, eq_comm]

/-- The permutation matrices of `n` points, as functions of the permutation. -/
def permMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Equiv.Perm (Fin n) → ℂ) :=
  fun i j g => if g j = i then 1 else 0

/-- Example: the endomorphisms of the permutation representation are the matrices that are constant
on the diagonal and off the diagonal. -/
theorem mem_endAlgebra_permMatrix_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} :
    T ∈ endAlgebra (permMatrix n) ↔
      (∀ i j, T i i = T j j) ∧ ∀ i j k l, i ≠ j → k ≠ l → T i j = T k l := by
  have key : T ∈ endAlgebra (permMatrix n) ↔
      ∀ (g : Equiv.Perm (Fin n)) (i j), T (g i) (g j) = T i j := by
    rw [mem_endAlgebra_iff, ← Matrix.ext_iff]
    constructor
    · intro h g i j
      simpa [permMatrix, Matrix.mul_apply] using congrFun (h (g i) j) g
    · intro h i j
      funext g
      obtain ⟨i, rfl⟩ := g.surjective i
      simpa [permMatrix, Matrix.mul_apply] using h g i j
  rw [key]
  constructor
  · refine fun h => ⟨fun i j => by simpa using (h (Equiv.swap i j) i i).symm,
      fun i j k l hij hkl => ?_⟩
    obtain ⟨g, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.1
      (Equiv.Perm.isMultiplyPretransitive (Fin n) 2) hij hkl
    exact (h g _ _).symm
  · rintro ⟨h1, h2⟩ g i j
    by_cases hij : i = j
    · subst hij
      exact h1 _ _
    · exact h2 _ _ _ _ (g.injective.ne hij) hij

/-- Example: the unipotent representation of the additive group on `ℂ²`, over its polynomial
functions. -/
theorem mem_endAlgebra_unipotent_iff {T : Matrix (Fin 2) (Fin 2) ℂ} :
    T ∈ endAlgebra !![1, X; 0, (1 : ℂ[X])] ↔ T 1 0 = 0 ∧ T 0 0 = T 1 1 := by
  have h : C (T 0 0) * X + C (T 0 1) = C (T 0 1) + C (T 1 1) * X ↔ T 0 0 = T 1 1 := by
    rw [add_comm, add_right_inj, mul_left_inj' X_ne_zero, C_inj]
  rw [mem_endAlgebra_iff, ← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Matrix.mul_apply, h]
  tauto

/-- Non-example: a matrix unit does not commute with the permutations of two points. -/
theorem single_notMem_endAlgebra :
    Matrix.single 0 0 1 ∉ endAlgebra (permMatrix 2) := fun h => by
  simpa using (mem_endAlgebra_permMatrix_iff.1 h).1 0 1

end Published.CompactQuantumGroup.EndAlgebraSanity
