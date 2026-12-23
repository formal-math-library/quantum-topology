/-
The graded multiplicities of indecomposable objects in a direct sum decomposition.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Graded multiplicities

In a category of graded modules the indecomposable objects come with all their grading shifts.  How
often the shifts of one of them occur in an object is recorded by a Laurent polynomial, whose
variable stands for the shift by one.

## Main definition

* `Published3.IsGradedMultiplicity P X m`: the Laurent polynomials `m i` are the graded
  multiplicities of the objects `P i` in `X`.
-/

namespace Published3

open CategoryTheory Limits

/-- The Laurent polynomials `m i` are the **graded multiplicities** of the objects `P i` in the
object `X`: there is a decomposition of `X` as a finite direct sum of shifts of these objects, in
which the coefficient of `T ^ a` in `m i` is the number of the summands that are `P i` shifted by
`a`.

See more: khovanov-lauda-i p.26
Convention: the source has a family of indecomposable graded projective modules, one of each kind up to shifts, for which the decomposition is unique and `m i` is the coefficient of the class of `P i` in that of `X`; here the objects of the family are arbitrary, and a decomposition is asked to exist. -/
def IsGradedMultiplicity {C : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    [HasShift C ℤ] {ι : Type*} (P : ι → C) (X : C) (m : ι → LaurentPolynomial ℤ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ι × ℤ), Nonempty (X ≅ ⨁ fun j => (P (s j).1)⟦(s j).2⟧) ∧
    ∀ i a, (m i).coeff a = Nat.card {j // s j = (i, a)}

end Published3
