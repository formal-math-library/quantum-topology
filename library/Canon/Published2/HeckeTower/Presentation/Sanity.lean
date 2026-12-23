/-
Tests for the universal property of the Hecke algebra of type A.
-/
import Canon.Lemmas.Hecke.Basic
import Canon.Published2.HeckeTower.Presentation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the universal property of the type A Hecke algebra

Adjacent transpositions and the matrices of the Burau representation satisfy the relations, and so
do the scalars `t` and `-1` but not a mixture of both.  Homomorphisms out of the Hecke algebra are
the same as families that satisfy the relations.
-/

namespace Published2.HeckeTower.PresentationSanity

variable {R : Type*} [CommRing R] {A : Type*} [Semiring A] [Algebra R A]

/-- The generators of the Hecke algebra satisfy its relations. -/
theorem isHeckeFamily_T (a b : R) (n : ℕ) :
    IsHeckeFamily a b n (HeckeAlgebraB.T a b : Fin (n - 1) → HeckeAlgebraB R a b n) :=
  ⟨HeckeAlgebraB.T_mul_self a b, HeckeAlgebraB.T_braid a b, HeckeAlgebraB.T_comm a b⟩

/-- The adjacent transpositions of `{0, 1, 2, 3}` satisfy the relations with parameters `0` and
`1` in the group algebra of the symmetric group. -/
theorem isHeckeFamily_swap : IsHeckeFamily (0 : R) 1 4 fun i : Fin 3 =>
    MonoidAlgebra.of R (Equiv.Perm (Fin 4)) (Equiv.swap i.castSucc i.succ) where
  quadratic i := by
    rw [← map_mul, Equiv.swap_mul_self, map_one, zero_smul, zero_add, map_one]
  braid i j h := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    revert h
    revert i j
    decide
  comm i j h := by
    rw [← map_mul, ← map_mul]
    congr 1
    revert h
    revert i j
    decide

/-- The matrices of the reduced Burau representation of the braid group on three strands satisfy
the relations with parameters `1 - t` and `t`. -/
theorem isHeckeFamily_burau (t : R) :
    IsHeckeFamily (1 - t) t 3 ![!![-t, 1; 0, 1], !![1, 0; t, -t]] where
  quadratic i := by
    fin_cases i <;> ext k l <;> fin_cases k <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring
  braid i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  comm i j h := by
    fin_cases i <;> fin_cases j <;> simp at h

/-- A constant family of scalars satisfies the relations exactly when the scalar is a root of the
quadratic relation. -/
theorem isHeckeFamily_const (a b r : R) (n : ℕ) :
    IsHeckeFamily a b (n + 2) (fun _ => r) ↔ r * r = a * r + b :=
  ⟨fun h => h.quadratic (0 : Fin (n + 1)),
    fun h => ⟨fun _ => h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-- Two different roots of the quadratic relation do not satisfy the relations on three strands:
the numbers `1` and `-1` are roots of `x ^ 2 = 1` and fail the braid relation. -/
theorem not_isHeckeFamily : ¬ IsHeckeFamily (0 : ℤ) 1 3 (![1, -1] : Fin 2 → ℤ) := fun h => by
  have := h.braid (0 : Fin 2) (1 : Fin 2) rfl
  revert this
  decide

/-- On four strands the first and the last element have to commute. -/
theorem IsHeckeFamily.first_last {a b : R} {g : Fin 3 → A} (h : IsHeckeFamily a b 4 g) :
    g 0 * g 2 = g 2 * g 0 :=
  h.comm 0 2 le_rfl

/-- The homomorphism has the given values on the generators. -/
theorem lift_T {a b : R} {n : ℕ} {g : Fin (n - 1) → A} (h : IsHeckeFamily a b n g)
    (i : Fin (n - 1)) : lift h (HeckeAlgebraB.T a b i) = g i :=
  HeckeAlgebraB.lift_T a b g _ _ _ i

/-- It is the only homomorphism with these values. -/
theorem eq_lift {a b : R} {n : ℕ} {g : Fin (n - 1) → A} (h : IsHeckeFamily a b n g)
    (φ : HeckeAlgebraB R a b n →ₐ[R] A) (hφ : ∀ i, φ (HeckeAlgebraB.T a b i) = g i) :
    φ = lift h :=
  HeckeAlgebraB.algHom_ext a b fun i => (hφ i).trans (lift_T h i).symm

/-- The values of a homomorphism on the generators satisfy the relations, so that every
homomorphism out of the Hecke algebra is given by such a family. -/
theorem exists_eq_lift {a b : R} {n : ℕ} (φ : HeckeAlgebraB R a b n →ₐ[R] A) :
    ∃ h : IsHeckeFamily a b n fun i => φ (HeckeAlgebraB.T a b i), φ = lift h := by
  have h : IsHeckeFamily a b n fun i => φ (HeckeAlgebraB.T a b i) :=
    ⟨fun i => by
      rw [← map_mul, HeckeAlgebraB.T_mul_self, map_add, map_smul, AlgHom.commutes],
    fun i j hij => by
      rw [← map_mul, ← map_mul, HeckeAlgebraB.T_braid a b i j hij, map_mul, map_mul],
    fun i j hij => by
      rw [← map_mul, HeckeAlgebraB.T_comm a b i j hij, map_mul]⟩
  exact ⟨h, eq_lift h φ fun _ => rfl⟩

/-- The character that sends every generator to `t`, for the relation `x ^ 2 = (t - 1) x + t`, has
the value `t ^ 2` on the product of the generators of the Hecke algebra on three strands. -/
theorem lift_const_mul (t : R) (h : IsHeckeFamily (t - 1) t 3 fun _ => t) :
    lift h (HeckeAlgebraB.T (t - 1) t 0 * HeckeAlgebraB.T (t - 1) t 1) = t ^ 2 := by
  rw [map_mul, lift_T, lift_T, pow_two]

end Published2.HeckeTower.PresentationSanity
