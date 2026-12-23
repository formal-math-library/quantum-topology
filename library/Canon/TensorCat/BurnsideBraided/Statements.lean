/-
Integral non-degenerate braided fusion categories of dimension a product of two prime
powers contain a non-trivial invertible object.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.FPdim
import Canon.TensorCat.Integral
import Canon.TensorCat.Invertible
import Canon.TensorCat.Nondegenerate
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Invertible objects of non-degenerate braided categories of dimension `p ^ a * q ^ b`

Statement of the braided step towards Burnside's theorem for fusion categories: an integral
non-degenerate braided fusion category whose Frobenius–Perron dimension is a non-trivial
product of two prime powers has an invertible object other than the unit object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- Over an algebraically closed field `k` of characteristic zero, let `C` be a braided
fusion category that is integral and non-degenerate, with `FPdim(C) = p ^ a * q ^ b` for
primes `p`, `q` and natural numbers `a`, `b` with `a + b > 0`. Then `C` has an invertible
object that is not isomorphic to the unit object.

Catalogue: qt-prop-non-degenerate-braided-categories-of-dimension-p-a-q-b-conta
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2011), Weakly group-theoretical and solvable fusion categories. -/
theorem exists_isInvertible_not_iso_unit_of_isNondegenerate
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (hC : IsIntegral k C) (hnd : IsNondegenerate k C)
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hab : 0 < a + b)
    (h : FPdimCat k C = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    ∃ X : C, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := sorry

end TensorCat
