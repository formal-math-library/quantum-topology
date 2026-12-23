import Canon.Algebra.Ring.Elementary
import Canon.Algebra.Group.Subgroup.Elementary
import Canon.Algebra.Algebra.Elementary
import Canon.Data.ZMod.Elementary
import Canon.RingTheory.UniqueFactorizationDomain.Elementary
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace Complex

/-- The ring `ℤ[i]` of Gaussian integers: the subring of `ℂ` of the complex numbers `a + b i`
with `a, b ∈ ℤ`. It is the image of Mathlib's abstract ring `GaussianInt` (`ℤ√-1`) under its
embedding `GaussianInt.toComplex : ⟨a, b⟩ ↦ a + b i`.
See more: shoup-computational-intro, Example 7.25, unnumbered (naming sentence).
Original citation: Milne, Algebraic Number Theory (course notes).
See more: Sharifi, Abstract Algebra, Examples 3.6.7(a); Stevenhagen, Number Rings; Druţu and Kapovich,
Geometric Group Theory.
Catalogue: nt-def-gaussian-integers. -/
def gaussianIntegers : Subring ℂ :=
  GaussianInt.toComplex.range

end Complex

namespace Rat

/-- `Q(m)`: the subring of `ℚ` of the rationals that can be written `a / b` with `a, b ∈ ℤ` and `b`
relatively prime to `m`, i.e. whose reduced denominator is prime to `m` (the reduced denominator
divides every admissible `b`). It is the localisation of `ℤ` at the primes dividing `m`. Shoup
takes `m` positive; for `m = 1` it is `ℚ`, and the value `m = 0` (not in the source) gives `ℤ`.
See more: shoup-computational-intro, Example 7.26, unnumbered (naming sentence).
Catalogue: nt-def-localization-of-z-at-primes-dividing-m-denominators-coprime. -/
def coprimeDenSubring (m : ℕ) : Subring ℚ where
  carrier := {q | Nat.Coprime q.den m}
  mul_mem' {p q} hp hq :=
    Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd p q) (Nat.Coprime.mul_left hp hq)
  one_mem' := by
    show Nat.Coprime (1 : ℚ).den m
    rw [Rat.den_one]
    exact Nat.coprime_one_left m
  add_mem' {p q} hp hq :=
    Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd p q) (Nat.Coprime.mul_left hp hq)
  zero_mem' := by
    show Nat.Coprime (0 : ℚ).den m
    rw [Rat.den_zero]
    exact Nat.coprime_one_left m
  neg_mem' {q} hq := by
    show Nat.Coprime (-q).den m
    rw [Rat.den_neg_eq_den]
    exact hq

end Rat
