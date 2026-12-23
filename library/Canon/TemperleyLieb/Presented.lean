/-
The Temperley–Lieb algebra given by generators and relations.
-/
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The presented Temperley–Lieb algebra

The Temperley–Lieb algebra `TL_n(τ)` as the quotient of a free algebra: generators
`e_1, …, e_{n-1}`, which commute when their indices differ by more than one, satisfy
`e_i e_j e_i = e_i` when their indices differ by one, and square to `τ e_i`.

* `TemperleyLiebB.PresentedTL k τ n`: the algebra.
* `TemperleyLiebB.PresentedTL.gen k τ n i`: its generators.
-/

namespace TemperleyLiebB

universe u

variable (k : Type u) [CommRing k] (τ : k) (n : ℕ)

/-- The relations between the generators `e 0, …, e (n - 2)` of the free algebra that present the
Temperley–Lieb algebra: `e i * e j` is related to `e j * e i` when `i` and `j` differ by more
than one, `e i * e j * e i` is related to `e i` when `i` and `j` differ by one, and `e i * e i`
is related to `τ • e i`. -/
def PresentedTL.Rel (x y : FreeAlgebra k (Fin (n - 1))) : Prop :=
  (∃ i j : Fin (n - 1), ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧
    x = FreeAlgebra.ι k i * FreeAlgebra.ι k j ∧ y = FreeAlgebra.ι k j * FreeAlgebra.ι k i) ∨
  (∃ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧
    x = FreeAlgebra.ι k i * FreeAlgebra.ι k j * FreeAlgebra.ι k i ∧ y = FreeAlgebra.ι k i) ∨
  ∃ i : Fin (n - 1), x = FreeAlgebra.ι k i * FreeAlgebra.ι k i ∧ y = τ • FreeAlgebra.ι k i

/-- The Temperley–Lieb algebra `TL_n(τ)` given by generators and relations: the quotient of the
free unital associative algebra on generators `e_1, …, e_{n-1}` by the two-sided ideal of the
relations `e_i e_j = e_j e_i` for `|i - j| > 1`, `e_i e_j e_i = e_i` for `|i - j| = 1` and
`e_i ^ 2 = τ e_i`.

See more: ohtsuki-problems-invariants p.94
Convention: the generators are indexed from `0`, so that the source's `e_{i+1}` is the generator with index `i < n - 1`; the complex numbers of the source are any commutative ring `k`; for `n = 0`, outside the source's `n ≥ 1`, there is no generator and the algebra is `k`, as it is for `n = 1`. -/
noncomputable def PresentedTL : AlgCat.{u} k :=
  AlgCat.of k (RingQuot (PresentedTL.Rel k τ n))

/-- The generator of the presented Temperley–Lieb algebra with index `i < n - 1`: the class of
the `i`-th generator of the free algebra. It is the source's `e_{i+1}`. -/
noncomputable def PresentedTL.gen (i : Fin (n - 1)) : PresentedTL k τ n :=
  RingQuot.mkAlgHom k (PresentedTL.Rel k τ n) (FreeAlgebra.ι k i)

end TemperleyLiebB
