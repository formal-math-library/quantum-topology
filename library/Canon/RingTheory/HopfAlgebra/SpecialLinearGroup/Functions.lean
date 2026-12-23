/-
The coordinate ring of the special linear group.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The coordinate ring of the special linear group

The functions on `SL_n` over a commutative ring `k` are the polynomials in the entries of a
square matrix modulo the relation `det = 1`. The Hopf algebra structure is in
`Canon.RingTheory.HopfAlgebra.SpecialLinearGroup`.

## Main definitions

* `HopfAlgebra.SpecialLinearFunctions k n`: the coordinate ring of `SL_n`.
* `HopfAlgebra.SpecialLinearFunctions.entry`: its coordinate functions.
-/

noncomputable section

open MvPolynomial Matrix

universe u v

namespace HopfAlgebra

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The relation `det - 1` among the matrix entries. -/
def specialLinearRelation : MvPolynomial (Fin n × Fin n) k :=
  (Matrix.of fun i j ↦ (X (i, j) : MvPolynomial (Fin n × Fin n) k)).det - 1

/-- The coordinate ring of the group scheme `SL_n` over the commutative ring `k`: the polynomial
ring in the entries of an `n × n` matrix modulo `det - 1`. Its points in a commutative `k`-algebra
are the matrices of determinant one. Only the ring is defined here; its Hopf algebra
structure is the instance of `Canon.RingTheory.HopfAlgebra.SpecialLinearGroup`.

See more: standard textbooks -/
def SpecialLinearFunctions : Type u :=
  MvPolynomial (Fin n × Fin n) k ⧸ Ideal.span {specialLinearRelation k n}

namespace SpecialLinearFunctions

instance : CommRing (SpecialLinearFunctions k n) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin n × Fin n) k ⧸ _))

instance : Algebra k (SpecialLinearFunctions k n) :=
  inferInstanceAs (Algebra k (MvPolynomial (Fin n × Fin n) k ⧸ _))

/-- The quotient map from the polynomials in the entries. -/
def mk : MvPolynomial (Fin n × Fin n) k →ₐ[k] SpecialLinearFunctions k n :=
  Ideal.Quotient.mkₐ k _

instance : Algebra.FiniteType k (SpecialLinearFunctions k n) :=
  Algebra.FiniteType.of_surjective (mk k n) (Ideal.Quotient.mkₐ_surjective k _)

/-- The coordinate function of `SL_n` taking a matrix to its `(i, j)` entry.

See more: standard textbooks -/
def entry (i j : Fin n) : SpecialLinearFunctions k n :=
  mk k n (X (i, j))

/-- The generic matrix. -/
def generic : Matrix (Fin n) (Fin n) (SpecialLinearFunctions k n) :=
  Matrix.of (entry k n)

/-- The generic matrix has determinant one. -/
theorem det_generic : (generic k n).det = 1 := by
  have h : mk k n (specialLinearRelation k n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [specialLinearRelation, map_sub, map_one, sub_eq_zero, AlgHom.map_det] at h
  exact h

variable {k n} {R : Type v} [CommRing R] [Algebra k R]

/-- A matrix of determinant one over `R` gives a point with values in `R`. -/
def lift (N : Matrix (Fin n) (Fin n) R) (hN : N.det = 1) :
    SpecialLinearFunctions k n →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval fun p : Fin n × Fin n ↦ N p.1 p.2) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, specialLinearRelation, map_sub, map_one, AlgHom.map_det,
      show (aeval fun p : Fin n × Fin n ↦ N p.1 p.2).mapMatrix
          (Matrix.of fun i j ↦ (X (i, j) : MvPolynomial (Fin n × Fin n) k)) = N from
        Matrix.ext fun i j ↦ aeval_X (fun p : Fin n × Fin n ↦ N p.1 p.2) (i, j),
      hN, sub_self, mul_zero]

/-- The values of the point of a matrix. -/
@[simp]
theorem lift_entry (N : Matrix (Fin n) (Fin n) R) (hN : N.det = 1) (i j : Fin n) :
    lift (k := k) N hN (entry k n i j) = N i j :=
  aeval_X (fun p : Fin n × Fin n ↦ N p.1 p.2) (i, j)

/-- Points are determined by their values at the entries. -/
theorem algHom_ext {f g : SpecialLinearFunctions k n →ₐ[k] R}
    (h : ∀ i j, f (entry k n i j) = g (entry k n i j)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ h i j)

end SpecialLinearFunctions

end HopfAlgebra
