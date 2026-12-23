import Canon.RingTheory.NilHecke.Idempotent
import Canon.RingTheory.NilHecke.Schubert.Calculus

noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra

variable (R : Type*) [CommRing R] [IsDomain R]

/-- In `NH₂`, the generator `u₀` sends `X₀` to `1`: `(X₀ - X₁)/(X₀ - X₁) = 1`.
Catalogue: qt-con-polynomial-representation-of-the-nilhecke-ring. -/
theorem polynomialRep_u_zero_X_zero_of_n_one :
    polynomialRep R 1 (u R 0) (X 0) = 1 := by
  rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  refine Schubert.divDiff_eq R 1 0 _ _ ?_
  simp [Perm.coxeterGen_eq_swap]

/-- In `NH₂`, the generator `u₀` sends `X₁` to `-1`: `(X₁ - X₀)/(X₀ - X₁) = -1`.
Catalogue: qt-con-polynomial-representation-of-the-nilhecke-ring. -/
theorem polynomialRep_u_zero_X_one_of_n_one :
    polynomialRep R 1 (u R 0) (X 1) = -1 := by
  rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  refine Schubert.divDiff_eq R 1 0 _ _ ?_
  simp [Perm.coxeterGen_eq_swap]

/-- In `NH₃`, the generator `u₁` kills `X₀`, which the transposition `s₁ = (1 2)` fixes.
Catalogue: qt-con-polynomial-representation-of-the-nilhecke-ring. -/
theorem polynomialRep_u_one_X_zero_of_n_two :
    polynomialRep R 2 (u R 1) (X 0) = 0 := by
  rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  refine Schubert.divDiff_eq R 2 1 _ _ ?_
  have h : (Perm.coxeterGen 2 1) 0 = 0 := by decide
  rw [mul_zero, rename_X, h, sub_self]

/-- In `NH₃`, along the braid word `u₀ u₁ u₀`: `u₀ u₁ u₀ · (X₀² X₁) = 1`, since
`∂₀(X₀² X₁) = X₀ X₁`, `∂₁(X₀ X₁) = X₀` and `∂₀(X₀) = 1`.
Catalogue: qt-con-polynomial-representation-of-the-nilhecke-ring. -/
theorem polynomialRep_u_zero_u_one_u_zero_of_n_two :
    polynomialRep R 2 (u R 0 * u R 1 * u R 0) (X 0 ^ 2 * X 1) = 1 := by
  have hu (j : Fin 2) : polynomialRep R 2 (u R j) = divDiff R j := by
    rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  have s00 : (Perm.coxeterGen 2 0) 0 = 1 := by decide
  have s01 : (Perm.coxeterGen 2 0) 1 = 0 := by decide
  have s10 : (Perm.coxeterGen 2 1) 0 = 0 := by decide
  have s11 : (Perm.coxeterGen 2 1) 1 = 2 := by decide
  have c0 : (0 : Fin 2).castSucc = 0 := rfl
  have c1 : (0 : Fin 2).succ = 1 := rfl
  have c2 : (1 : Fin 2).castSucc = 1 := rfl
  have c3 : (1 : Fin 2).succ = 2 := rfl
  have h1 : divDiff R 0 (X 0 ^ 2 * X 1 : MvPolynomial (Fin 3) R) = X 0 * X 1 := by
    refine Schubert.divDiff_eq R 2 0 _ _ ?_
    rw [map_mul, map_pow, rename_X, rename_X, s00, s01, c0, c1]
    ring
  have h2 : divDiff R 1 (X 0 * X 1 : MvPolynomial (Fin 3) R) = X 0 := by
    refine Schubert.divDiff_eq R 2 1 _ _ ?_
    rw [map_mul, rename_X, rename_X, s10, s11, c2, c3]
    ring
  have h3 : divDiff R 0 (X 0 : MvPolynomial (Fin 3) R) = 1 := by
    refine Schubert.divDiff_eq R 2 0 _ _ ?_
    rw [rename_X, s00, c0, c1]
    ring
  rw [map_mul (polynomialRep R 2), map_mul (polynomialRep R 2), hu, hu, Module.End.mul_apply,
    Module.End.mul_apply, h1, h2, h3]

end NilHeckeAlgebra
