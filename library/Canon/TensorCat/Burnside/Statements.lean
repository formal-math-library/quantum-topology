/-
Burnside's theorem for fusion categories and its corollary on weakly integral categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.FPdim
import Canon.TensorCat.Integral
import Canon.TensorCat.Solvable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Burnside's theorem for fusion categories

Statements of the analogue for fusion categories of Burnside's `p^a q^b` theorem: a fusion
category whose Frobenius–Perron dimension is a product of two prime powers is solvable, and
a weakly integral fusion category of such dimension is weakly group-theoretical.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Burnside's theorem for fusion categories.** Over an algebraically closed field `k` of
characteristic zero, a fusion category `C` with `FPdim(C) = p ^ r * q ^ s`, for primes `p`,
`q` and natural numbers `r`, `s`, is solvable.

Catalogue: qt-thm-burnside-s-theorem-for-fusion-categories
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2011), Weakly group-theoretical and solvable fusion categories. -/
theorem isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s) :
    IsSolvable k C := sorry

/-- Over an algebraically closed field `k` of characteristic zero, a weakly integral fusion
category `C` whose Frobenius–Perron dimension has at most two prime divisors, that is
`FPdim(C) = p ^ a * q ^ b` for primes `p`, `q` and natural numbers `a`, `b`, is weakly
group-theoretical.

Catalogue: qt-cor-weakly-integral-fusion-categories-divisible-by-at-most-two-p
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2011), Weakly group-theoretical and solvable fusion categories. -/
theorem isWeaklyGroupTheoretical_of_isWeaklyIntegral_of_FPdimCat_eq
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (hC : IsWeaklyIntegral k C) (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    IsWeaklyGroupTheoretical k C := sorry

end TensorCat
