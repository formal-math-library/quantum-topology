/-
The diagonal torus of the general linear group, its characters and their differentials.
-/
import Canon.LinearAlgebraicGroup.LieAlgebra
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The diagonal torus

The invertible diagonal matrices are a maximal torus of the general linear group.  Its characters
are the Laurent monomials in the diagonal entries, and the differentials of the entries themselves
are the coordinate forms on the Lie algebra of diagonal matrices.

## Main definitions

* `Published3.diagonalTorus n R`: the group of invertible diagonal matrices.
* `Published3.diagonalCharacter k`: the character with the exponents `k`.
* `Published3.diagonalWeight a`: the differential of the entry at `a`.
-/

open LinearAlgebraicGroup

namespace Published3

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The **diagonal torus** of the general linear group over a commutative ring `R`: the group of the
invertible diagonal matrices.

See more: getz-hahn p.14 -/
def diagonalTorus (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] : Subgroup (GL n R) where
  carrier := {t | (t : Matrix n n R).IsDiag}
  one_mem' := Matrix.isDiag_one
  mul_mem' {s t} hs ht := by
    change (s.1 * t.1).IsDiag
    rw [← Matrix.IsDiag.diagonal_diag hs, ← Matrix.IsDiag.diagonal_diag ht,
      Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  inv_mem' {t} ht := by
    change ((t⁻¹ : GL n R) : Matrix n n R).IsDiag
    rw [Matrix.coe_units_inv, ← Matrix.IsDiag.diagonal_diag ht, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _

theorem diagonalTorus_mul_apply (s t : diagonalTorus n R) (a : n) :
    (s.1.1 * t.1.1) a a = s.1.1 a a * t.1.1 a a := by
  rw [← Matrix.IsDiag.diagonal_diag s.2, Matrix.diagonal_mul]
  simp

/-- The entry at `a` of the matrices in the diagonal torus. -/
def diagonalEntry (a : n) : diagonalTorus n R →* Rˣ where
  toFun t := ⟨t.1.1 a a, t⁻¹.1.1 a a, by
    rw [← diagonalTorus_mul_apply t t⁻¹ a, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    simp, by
    rw [← diagonalTorus_mul_apply t⁻¹ t a, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    simp⟩
  map_one' := Units.ext (Matrix.one_apply_eq a)
  map_mul' s t := Units.ext (diagonalTorus_mul_apply s t a)

/-- The **character** of the diagonal torus with the exponents `k`: it sends the diagonal matrix
with the entries `tₐ` to the product of the powers `tₐ ^ kₐ`.

See more: getz-hahn p.14 -/
def diagonalCharacter (k : n → ℤ) : diagonalTorus n R →* Rˣ where
  toFun t := ∏ a, diagonalEntry a t ^ k a
  map_one' := by simp
  map_mul' s t := by simp [mul_zpow, Finset.prod_mul_distrib]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The **weight** `εₐ` of the diagonal torus of `GL n ℂ`: the differential of the entry at `a`, as
a linear form on the Lie algebra of the torus.  It sends a diagonal matrix to its entry at `a`.

See more: standard textbooks -/
def diagonalWeight (a : n) : Module.Dual ℂ (lieAlgebra (diagonalTorus n ℂ)) :=
  Matrix.entryLinearMap ℂ ℂ a a ∘ₗ (lieAlgebra (diagonalTorus n ℂ)).toSubmodule.subtype

end Published3
