/-
The module T⁺ of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.RelativeGrading
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The tower

The Heegaard Floer homology `HF⁺` of the three-sphere is the graded module `T⁺ = F[U, U⁻¹] / U ·
F[U]` over `F[U]`, and `HF⁺` of every rational homology sphere contains one copy of it in each
`Spin^c` structure.

* `Published3.PlusTower R`: the module `T⁺` over `R[U]`.
* `Published3.PlusTower.piece d k`: the elements of degree `k`, when the class of `1` has degree
  `d`.
* `Published3.HasTowerHomology`: the homology of a graded complex over `R[U]` is `T⁺`.
-/

open HeegaardFloer
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace Published3

/-- The **tower** `T⁺ = R[U, U⁻¹] / U · R[U]`, a module over the polynomial ring `R[U]`.

See more: ni-wu-cosmetic-surgeries-knots p.4 ; gainullin-knots-complements p.9
Convention: for any commutative ring `R`; the sources take a field. -/
abbrev PlusTower (R : Type*) [CommRing R] : Type _ :=
  R[T;T⁻¹] ⧸ Submodule.span R[X] {(LaurentPolynomial.T 1 : R[T;T⁻¹])}

variable {R : Type*} [CommRing R]

/-- The elements of degree `k` of the graded tower `T⁺_d`, in which the class of `1` has the
rational degree `d` and multiplication by `U` lowers the degree by two.

See more: gainullin-knots-complements p.9 -/
def PlusTower.piece (d k : ℚ) : AddSubgroup (PlusTower R) :=
  AddSubgroup.closure {t | ∃ (n : ℤ) (r : R), k = d - 2 * n ∧
    t = Submodule.Quotient.mk (LaurentPolynomial.C r * LaurentPolynomial.T n)}

/-- The homology of the complex of free modules with basis `B`, differential `δ` and variable `U`,
graded by `gr` shifted by `c`, is the **graded tower** `T⁺_d`. For `d = 0` this is the homology
`HF⁺` of the three-sphere.

See more: gainullin-knots-complements p.9
Convention: an absolute grading by the rationals is a relative grading by the integers and a constant `c`. -/
def HasTowerHomology {B : Type*} (U δ : Module.End R (B →₀ R)) (gr : B → ℤ) (c d : ℚ) : Prop :=
  ∃ φ : polynomialHomology U δ ≃ₗ[R[X]] PlusTower R,
    ∀ (q : ℚ) h, h ∈ ⨆ (k : ℤ) (_ : k + c = q), homologyPiece U δ gr k ↔
      φ h ∈ PlusTower.piece d q

end Published3
