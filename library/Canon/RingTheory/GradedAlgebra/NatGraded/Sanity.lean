import Canon.RingTheory.GradedAlgebra.NatGraded
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for graded algebras as bundled objects

The tests of `Canon.RingTheory.GradedAlgebra.NatGraded`.

* Laws: the unit and the scalars have degree `0`, degrees add under products, the algebra is the
  direct sum of its parts, the parts span it, parts of different degrees meet in zero, every
  element is in exactly one way a finitely supported family of homogeneous components, and the
  unit of a nonzero graded algebra has no positive degree.
* Examples: the polynomials in two variables graded by the total degree, where the variables
  have degree `1`, their product has degree `2`, a variable is not of degree `0`, and the sum of
  a variable and the unit has no degree at all; the tensor algebra of a module, in which the
  vectors have degree `1`.
* Families that are no gradings: all of `ℚ` placed in degree `1`, and all of `ℚ` placed in every
  degree.
-/

namespace NatGradedAlgebraSanity

universe u v

section Laws

variable {k : Type u} [CommRing k]

/-- The unit of a graded algebra has degree `0`. -/
theorem one_mem_grading_zero (A : NatGradedAlgebra.{u, v} k) : (1 : A.carrier) ∈ A.grading 0 :=
  SetLike.GradedOne.one_mem

/-- The scalars of a graded algebra have degree `0`. -/
theorem algebraMap_mem_grading_zero (A : NatGradedAlgebra.{u, v} k) (r : k) :
    algebraMap k A.carrier r ∈ A.grading 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem

/-- In a graded algebra the product of elements of degrees `d` and `e` has degree `d + e`. -/
theorem mul_mem_grading (A : NatGradedAlgebra.{u, v} k) {d e : ℕ} {x y : A.carrier}
    (hx : x ∈ A.grading d) (hy : y ∈ A.grading e) : x * y ∈ A.grading (d + e) :=
  SetLike.GradedMul.mul_mem hx hy

/-- A graded algebra is the direct sum of its parts. -/
theorem isInternal_grading (A : NatGradedAlgebra.{u, v} k) : DirectSum.IsInternal A.grading :=
  DirectSum.Decomposition.isInternal A.grading

/-- The parts of a graded algebra span it. -/
theorem iSup_grading (A : NatGradedAlgebra.{u, v} k) : ⨆ d, A.grading d = ⊤ :=
  (isInternal_grading A).submodule_iSup_eq_top

/-- In a graded algebra only `0` has two different degrees. -/
theorem eq_zero_of_mem_grading_of_mem_grading (A : NatGradedAlgebra.{u, v} k) {d e : ℕ}
    (hde : d ≠ e) {x : A.carrier} (hd : x ∈ A.grading d) (he : x ∈ A.grading e) : x = 0 :=
  Submodule.disjoint_def.1
    ((isInternal_grading A).submodule_iSupIndep.pairwiseDisjoint hde) x hd he

/-- Every element of a graded algebra is the sum of exactly one finitely supported family of
homogeneous components. -/
theorem existsUnique_components (A : NatGradedAlgebra.{u, v} k) (x : A.carrier) :
    ∃! f : DirectSum ℕ fun d => A.grading d, DirectSum.coeAddMonoidHom A.grading f = x :=
  (isInternal_grading A).existsUnique x

/-- The unit of a graded algebra that is not zero has no positive degree. -/
theorem one_notMem_grading_succ (A : NatGradedAlgebra.{u, v} k) [Nontrivial A.carrier] (d : ℕ) :
    (1 : A.carrier) ∉ A.grading (d + 1) := fun h =>
  one_ne_zero (eq_zero_of_mem_grading_of_mem_grading A (Nat.succ_ne_zero d).symm
    (one_mem_grading_zero A) h)

end Laws

section Polynomials

open MvPolynomial

/-- Example: the polynomials in two variables over `k`, graded by the total degree. -/
noncomputable def polynomials (k : Type u) [CommRing k] : NatGradedAlgebra.{u, u} k where
  carrier := MvPolynomial (Fin 2) k
  grading := homogeneousSubmodule (Fin 2) k
  gradedAlgebra := MvPolynomial.gradedAlgebra

variable (k : Type u) [CommRing k]

/-- In the graded algebra of the polynomials each variable has degree `1`. -/
theorem X_mem_polynomials_grading_one (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) k) ∈ (polynomials k).grading 1 :=
  (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k i)

/-- In the graded algebra of the polynomials the product of the two variables has degree `2`. -/
theorem X_mul_X_mem_polynomials_grading_two :
    (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ (polynomials k).grading 2 :=
  mul_mem_grading (polynomials k) (X_mem_polynomials_grading_one k 0)
    (X_mem_polynomials_grading_one k 1)

/-- Over a nonzero ring a variable is not a polynomial of degree `0`. -/
theorem X_notMem_polynomials_grading_zero [Nontrivial k] (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) k) ∉ (polynomials k).grading 0 := fun h =>
  X_ne_zero i (eq_zero_of_mem_grading_of_mem_grading (polynomials k) zero_ne_one h
    (X_mem_polynomials_grading_one k i))

/-- Over a nonzero ring the polynomial `X₀ + 1` is not homogeneous: it lies in no part of the
grading, although it is the sum of an element of degree `1` and one of degree `0`. -/
theorem X_add_one_notMem_polynomials_grading [Nontrivial k] (d : ℕ) :
    (X 0 + 1 : MvPolynomial (Fin 2) k) ∉ (polynomials k).grading d := by
  intro h
  have h' : IsHomogeneous (X 0 + 1 : MvPolynomial (Fin 2) k) d :=
    (mem_homogeneousSubmodule d _).1 h
  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h0 => by
    simpa using DFunLike.congr_fun h0 0
  have e0 : Finsupp.weight (1 : Fin 2 → ℕ) 0 = d :=
    h' (by rw [coeff_add, coeff_X, coeff_one, if_neg hne.symm, if_pos rfl, zero_add]
           exact one_ne_zero)
  have e1 : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.single 0 1) = d :=
    h' (by rw [coeff_add, coeff_X, coeff_one, if_pos rfl, if_neg hne, add_zero]
           exact one_ne_zero)
  rw [map_zero] at e0
  rw [Finsupp.weight_single, ← e0] at e1
  simp at e1

end Polynomials

section TensorAlgebra

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- Example: the tensor algebra of a module, graded by the tensor powers. -/
noncomputable def tensorAlgebra : NatGradedAlgebra.{u, u} k where
  carrier := TensorAlgebra k M
  grading := (LinearMap.range (TensorAlgebra.ι k : M →ₗ[k] TensorAlgebra k M) ^ ·)

/-- In the graded tensor algebra the vectors have degree `1`. -/
theorem ι_mem_tensorAlgebra_grading_one (x : M) :
    TensorAlgebra.ι k x ∈ (tensorAlgebra k M).grading 1 := by
  change _ ∈ LinearMap.range (TensorAlgebra.ι k : M →ₗ[k] TensorAlgebra k M) ^ 1
  rw [pow_one]
  exact LinearMap.mem_range_self _ x

/-- In the graded tensor algebra the product of two vectors has degree `2`. -/
theorem ι_mul_ι_mem_tensorAlgebra_grading_two (x y : M) :
    TensorAlgebra.ι k x * TensorAlgebra.ι k y ∈ (tensorAlgebra k M).grading 2 :=
  mul_mem_grading (tensorAlgebra k M) (ι_mem_tensorAlgebra_grading_one k M x)
    (ι_mem_tensorAlgebra_grading_one k M y)

/-- In the graded tensor algebra of a module over a nonzero ring a vector other than zero has
degree `1` and not degree `0`: it is not a scalar. -/
theorem ι_notMem_tensorAlgebra_grading_zero [Nontrivial k] {x : M} (hx : x ≠ 0) :
    TensorAlgebra.ι k x ∉ (tensorAlgebra k M).grading 0 := fun h =>
  hx ((TensorAlgebra.ι_eq_zero_iff k x).1
    (eq_zero_of_mem_grading_of_mem_grading (tensorAlgebra k M) zero_ne_one h
      (ι_mem_tensorAlgebra_grading_one k M x)))

end TensorAlgebra

section NonExamples

/-- The family of submodules of `ℚ` with all of `ℚ` in degree `1` and zero in the other
degrees. -/
def allInDegreeOne (d : ℕ) : Submodule ℚ ℚ :=
  if d = 1 then ⊤ else ⊥

/-- Non-example: all of `ℚ` placed in degree `1` is no grading of the algebra `ℚ`, since the
unit of a graded algebra has degree `0`. -/
theorem isEmpty_gradedAlgebra_allInDegreeOne : IsEmpty (GradedAlgebra allInDegreeOne) := by
  refine ⟨fun h => ?_⟩
  have h1 : (1 : ℚ) ∈ allInDegreeOne 0 := SetLike.GradedOne.one_mem
  rw [allInDegreeOne, if_neg (by decide), Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Non-example: all of `ℚ` placed in every degree is no grading of the algebra `ℚ`, since
parts of different degrees of a graded algebra meet in zero. -/
theorem isEmpty_gradedAlgebra_top :
    IsEmpty (GradedAlgebra fun _ : ℕ => (⊤ : Submodule ℚ ℚ)) := by
  refine ⟨fun h => ?_⟩
  have hd := (DirectSum.Decomposition.isInternal
    (fun _ : ℕ => (⊤ : Submodule ℚ ℚ))).submodule_iSupIndep.pairwiseDisjoint zero_ne_one
  exact one_ne_zero (Submodule.disjoint_def.1 hd 1 Submodule.mem_top Submodule.mem_top)

end NonExamples

end NatGradedAlgebraSanity
